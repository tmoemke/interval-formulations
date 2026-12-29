/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateProduct
public import IntervalSums.EnumerateRows
public import IntervalSums.Compact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable generation of compact labels

The dependent products run over the prescribed lengths, including the
rows that begin inside a block. Their costs include constructing all
shorter rows. No equality test on functions is used.
-/
namespace IntervalSums.Enumerate
open Enumeration Packets ListCode Protocol

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

def row (m k i : ℕ) : Enumeration (Row m k i) := rows (cells m k) (len m k i)

def strand (m k : ℕ) : Enumeration ((Fin k → Row m k 0) ×
    (∀ i : Fin (m-k/2+1), Row m k i)) :=
  (pi (fun _ : Fin k => row m k 0)).prod
    (pi (A := fun i : Fin (m-k/2+1) => Row m k i) (fun i => row m k i))

def family (m : ℕ) : Enumeration (Family m) :=
  pi (A := fun k : Fin (Full.cap m) =>
    (Fin k.val → Row m k 0) × (∀ i : Fin (m-k.val/2+1), Row m k i)) (fun k => strand m k)

def contents (m : ℕ) : Enumeration (Contents m) :=
  pi (fun _ : Fin 96 => pi (fun _ : Fin 3 => family m))

def headers (n m : ℕ) : Enumeration (Headers n m) :=
  pi (fun _ : Fin (Full.cap m) => pi (fun _ : Fin (2*Full.cap m) =>
    ((fins (digits n)).prod bools).option))

def tags (n m : ℕ) : Enumeration (Tag n m) :=
  (contents m).prod ((headers n m).prod (fins (2^(2*Full.cap m))))

def rowCost (m : ℕ) := 1 + 3*cells m (Full.cap m)*(2^m+1)
def strandCost (m : ℕ) := 3 + (Full.cap m + (m+1))*(rowCost m+2)
def familyCost (m : ℕ) := 1 + Full.cap m * (strandCost m+2)
def contentsCost (m : ℕ) := 1 + 96 * (1 + 3 * (familyCost m+2) + 2)
def headersCost (m : ℕ) := 1 + Full.cap m * (1 + 2*Full.cap m * (4+2) + 2)
def tagCost (m : ℕ) := contentsCost m + (headersCost m + 1 + 1) + 1

variable {m k : ℕ}

theorem row_bound (hk : k ≤ Full.cap m) (i : ℕ) : (row m k i).Bounded (rowCost m) := by
  have hc : 0 < cells m k := by unfold cells; positivity
  have hl : len m k i ≤ 2^m+1 := Nat.add_le_add_right
    ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le m (k/2)))) _
  constructor
  · exact List.length_pos_of_mem ((row m k i).listed
      ⟨fun _ => ⟨0,hc⟩,monotone_const⟩)
  rw [row,Enumeration.length]
  apply (rows_bound hc _).trans
  apply Nat.mul_le_mul_right
  unfold rowCost cells
  gcongr

theorem strand_bound (hk : k ≤ Full.cap m) : (strand m k).Bounded (strandCost m) := by
  unfold strand
  apply Bounded.mono ((Bounded.pi (fun _ => row_bound hk 0)).prod
    (Bounded.pi (fun i => row_bound hk i)))
  rw [strandCost,add_mul (Full.cap m) (m+1)]
  have hh := Nat.mul_le_mul_right (rowCost m+2) hk
  have hf := Nat.mul_le_mul_right (rowCost m+2) (by omega : m-k/2+1 ≤ m+1)
  omega

theorem family_bound (m : ℕ) : (family m).Bounded (familyCost m) :=
  Bounded.pi (fun k => strand_bound k.isLt.le)

theorem contents_bound (m : ℕ) : (contents m).Bounded (contentsCost m) :=
  Bounded.pi (fun _ => Bounded.pi (fun _ => family_bound m))

theorem headers_bound (n m : ℕ) : (headers n m).Bounded (headersCost m) :=
  Bounded.pi (fun _ => Bounded.pi (fun _ =>
    ((Bounded.fins (Nat.succ_pos _)).prod Bounded.bools).option))

theorem tags_bound (n m : ℕ) : (tags n m).Bounded (tagCost m) :=
  (contents_bound m).prod ((headers_bound n m).prod (Bounded.fins (Nat.two_pow_pos _)))

theorem tags_size (n m : ℕ) :
    (tags n m).entries.length ≤ Compact.tagBound n m ∧
    (tags n m).visits ≤ tagCost m * Compact.tagBound n m := by
  have ht := (tags n m).length.le.trans (Compact.tag_size n m)
  exact ⟨ht,(tags_bound n m).cost.trans (Nat.mul_le_mul_left _ ht)⟩

private def polynomial (q b : ℕ) :=
  let cap := 2*b
  let row := 1 + 3*(2*(q*(cap+1)^2))*(q+1)
  let strand := 3+(cap+b)*(row+2)
  let family := 1+cap*(strand+2)
  let contents := 1+96*(1+3*(family+2)+2)
  let headers := 1+cap*(1+2*cap*(4+2)+2)
  contents + (headers + 1 + 1) + 1

theorem tagCost_le (m : ℕ) : tagCost m ≤ 196000 * (2^m)^6 := by
  let q := 2^m
  have hb : m+1 ≤ q := Nat.lt_two_pow_self
  have hq : 1 ≤ q := by omega
  change polynomial q (m+1) ≤ 196000 * q^6
  apply le_trans (b := polynomial q q)
  · unfold polynomial
    dsimp only
    gcongr
  have h (i : ℕ) (hi : i ≤ 6) : q^i ≤ q^6 := Nat.pow_le_pow_right hq hi
  unfold polynomial
  dsimp only
  linarith [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide)]

end IntervalSums.Enumerate
