/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalReadCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Metering the price of an annotation

Each coordinate takes one pass over the address weights for the
denominator and three passes for the cut sums. Recomputing a full
packet and the coordinates for every comparison is allowed. The
budget includes all six endpoint tests even if a slot is invalid.
-/
namespace IntervalSums.Enumerate.Local
open Finset Geometry Packets Protocol

variable {n H m : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)

/-- Four address traversals and fixed arithmetic in a coordinate. -/
def coordOps (z : ℕ) := 64 * (z+1)

def probeOps (m z : ℕ) := 256 * width m + 3 * coordOps z + 128

def probe (e l r : ℕ) (b : Tag n m) (z : Z) (k : ℕ) (p : Fin 96) (i : Fin 3)
    (a : ℕ) : Meter Bool :=
  let v := readMark e b.2.2.val b.1 k 0 p i a
  (D.test (D.level z) (precision m k) l r z i v.1,
    v.2 + 3 * coordOps (Fintype.card Z) + 128)

theorem probe_val (e l r : ℕ) (b : Tag n m) (z : Z) (k : ℕ) (p : Fin 96) (i : Fin 3)
    (a : ℕ) :
    (probe D e l r b z k p i a).1 =
      D.test (D.level z) (precision m k) l r z i (report b e k p i a) := by
  simp only [probe,readMark_val,report]

theorem probe_le (e l r : ℕ) (b : Tag n m) (z : Z) (k : ℕ) (p : Fin 96) (i : Fin 3)
    (a : ℕ) :
    (probe D e l r b z k p i a).2 ≤ probeOps m (Fintype.card Z) :=
  Nat.add_le_add_right (Nat.add_le_add_right (readMark_le ..) _) _

def rankOps (m z : ℕ) := width m * (probeOps m z + 2) + 128

def rank (h k q : ℕ) (p : Fin 96) (i : Fin 3) (f : ℕ → Meter Bool) : Meter ℚ :=
  let v := total (range (q-1)) fun a =>
    let t := f (a+1)
    (if t.1 then (1:ℚ) else 0,t.2+1)
  ((pick k 0 p i : ℚ) * 2^h + (2:ℚ)^h / q * v.1,v.2+128)

theorem rank_val (h k q : ℕ) (p : Fin 96) (i : Fin 3) (f : Fin 3 → ℕ → Meter Bool) :
    (rank h k q p i (f i)).1 =
      PriceData.estimate h k q p (fun j a => (f j a).1) i := by
  simp only [rank,total_val,PriceData.estimate]

theorem rank_le (h k : ℕ) (p : Fin 96) (i : Fin 3) (f : ℕ → Meter Bool)
    {c : ℕ} (hf : ∀ a, (f a).2 ≤ probeOps m c) :
    (rank h k (Full.resolution m k) p i f).2 ≤ rankOps m c := by
  apply Nat.add_le_add_right
  refine (total_le _ _ (b := probeOps m c+1) fun _ _ => Nat.succ_le_succ (hf _)).trans ?_
  rw [card_range]
  exact Nat.mul_le_mul_right _ (by have := marks_le m k; omega)

def billOps (m z : ℕ) := 3 * rankOps m z + 6 * probeOps m z + 1024

def bill (e l r : ℕ) (b : Tag n m) (z : Z) (k : ℕ) (p : Fin 96) : Meter ℚ :=
  let h := D.level z
  let q := Full.resolution m k
  let f := probe D e l r b z k p
  let a := rank h k q p 0 (f 0)
  let c := rank h k q p 1 (f 1)
  let d := rank h k q p 2 (f 2)
  let s := D.scale z
  (if e = h+k then
    if D.passes l r k q p z (fun i j => (f i j).1) then
      D.correction z (get k 0 p).part (PriceData.answer s a.1 c.1) (PriceData.answer s c.1 d.1)
    else 0
  else 0,
    a.2 + c.2 + d.2 + 6 * probeOps m (Fintype.card Z) + 1024)

theorem bill_val (e l r : ℕ) (b : Tag n m) (z : Z) (k : ℕ) (p : Fin 96) :
    (bill D e l r b z k p).1 = D.bill m e l r (report b e) z k p := by
  simp only [bill,PriceData.bill,PriceData.localValue,rank_val,probe_val]

theorem bill_le (e l r : ℕ) (b : Tag n m) (z : Z) (k : ℕ) (p : Fin 96) :
    (bill D e l r b z k p).2 ≤ billOps m (Fintype.card Z) := by
  have he (i : Fin 3) := rank_le (D.level z) k p i _ (probe_le D e l r b z k p i)
  have := he 0
  have := he 1
  have := he 2
  simp only [bill,billOps]
  omega

/-- Both directions are charged for the entire range of turns. -/
def feeOps (m : ℕ) := 2 * (Full.cap m * 128) + 128

def rowOps (m z : ℕ) :=
  Full.cap m * (96 * (billOps m z + 1) + 1) + feeOps m + 64

def row (e l r : ℕ) (b : Tag n m) (z : Z) : Meter ℚ :=
  let v := total (range (Full.cap m)) fun k => total univ (bill D e l r b z k)
  let a := Turns.memory (Full.cap m) b.2.2.val
  let penalty := if D.level z = e ∧ l ≤ D.cuts 1 z ∧ D.cuts 1 z ≤ r then
    |D.weight z| * PriceData.fee H e (Full.cap m) a (2^m) else 0
  (D.weight z * v.1 - penalty,v.2 + feeOps m + 64)

theorem row_le (e l r : ℕ) (b : Tag n m) (z : Z) :
    (row D e l r b z).2 ≤ rowOps m (Fintype.card Z) := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  conv_rhs => rw [← card_range (Full.cap m)]
  apply total_le
  intro k hk
  simpa only [card_univ,Fintype.card_fin] using
    total_le univ _ (fun p _ => bill_le D e l r b z k p)

def priceOps (m z : ℕ) := z * (rowOps m z + 1) + 8

def price (e l u : ℕ) (b : Tag n m) : Meter ℚ :=
  let v := total univ (row D e l (u-1) b)
  (v.1,v.2+8)

theorem price_val (e l u : ℕ) (b : Tag n m) :
    (price D e l u b).1 = D.price m e l u b := by
  simp only [price,total_val,row,bill_val,PriceData.price,PriceData.charge,
    PriceData.income,PriceData.localFee,sum_sub_distrib]

theorem price_le (e l u : ℕ) (b : Tag n m) :
    (price D e l u b).2 ≤ priceOps m (Fintype.card Z) := by
  apply Nat.add_le_add_right
  simpa only [card_univ] using total_le univ _ (fun z _ => row_le D e l (u-1) b z)

theorem price_eq (e l u : ℕ) (b : Tag n m) :
    ((price D e l u b).1 : ℝ) = (Protocol.rules P L w m).price e l u b := by
  rw [price_val,D.price_eq]

end IntervalSums.Enumerate.Local
