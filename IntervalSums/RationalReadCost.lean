/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalPrice
public import IntervalSums.RationalJudge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arithmetic work in the annotation and price routines

Use natural and rational arithmetic, fixed-width tuple projections,
comparisons, shifts, ceiling logarithm, table access and input score
evaluation as primitives. This counts operations, not their bit cost.
Each fixed-size formula has a uniform allowance. The loops are explicit,
including visits to elements ultimately discarded by filters.

The second component is a work allowance. The sums and conjunctions
below accumulate the result and work together, in a single traversal.
-/
namespace IntervalSums.Enumerate.Local
open Finset Geometry Packets Protocol

abbrev Meter (X : Type) := X × ℕ

variable {X J : Type}

def total [AddCommMonoid X] (s : Finset J) (f : J → Meter X) : Meter X :=
  ∑ i ∈ s, let v := f i; (v.1,v.2+1)

theorem total_val [AddCommMonoid X] (s : Finset J) (f : J → Meter X) :
    (total s f).1 = ∑ i ∈ s, (f i).1 := Prod.fst_sum

theorem total_le [AddCommMonoid X] (s : Finset J) (f : J → Meter X) {b : ℕ}
    (h : ∀ i ∈ s, (f i).2 ≤ b) : (total s f).2 ≤ s.card * (b+1) := by
  rw [total,Prod.snd_sum,← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i hi => Nat.succ_le_succ (h i hi)

def every (s : Finset J) (f : J → Meter Bool) : Meter Bool :=
  let v := total s fun i => let u := f i; (if u.1 then 0 else (1:ℕ),u.2+1)
  (decide (v.1 = 0),v.2+1)

theorem every_iff (s : Finset J) (f : J → Meter Bool) :
    (every s f).1 = true ↔ ∀ i ∈ s, (f i).1 = true := by
  simp only [every,decide_eq_true_eq,total_val,sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)]
  simp

theorem every_le (s : Finset J) (f : J → Meter Bool) {b : ℕ}
    (h : ∀ i ∈ s, (f i).2 ≤ b) : (every s f).2 ≤ s.card * (b+2) + 1 := by
  apply Nat.succ_le_succ
  exact total_le s _ (b := b+1) (fun i hi => Nat.succ_le_succ (h i hi))

/-- The order statistic used by packet decoding needs just one scan.
This avoids any assumption about the cost of constructing an order
isomorphism in a library. -/
theorem rank_eq (s : Finset ℕ) {i : ℕ} (hi : i ∈ s) :
    (s.filter (· < i)).card = ((s.orderIsoOfFin rfl).symm ⟨i,hi⟩).val := by
  let e := s.orderIsoOfFin rfl
  change _ = (e.symm ⟨i,hi⟩).val
  rw [← Fin.card_Iio]
  apply card_bij (fun a ha => e.symm ⟨a,(mem_filter.mp ha).1⟩)
  · intro j hj
    exact mem_Iio.mpr (e.symm.lt_iff_lt.mpr (by exact (mem_filter.mp hj).2))
  · intro j hj k hk he
    exact congrArg Subtype.val (e.symm.injective he)
  · intro j hj
    exact ⟨(e j).val,mem_filter.mpr ⟨(e j).property,e.lt_symm_apply.mp (mem_Iio.mp hj)⟩,
      e.symm_apply_apply j⟩

def scan {N C : ℕ} (s : Finset ℕ) (v : ListCode.Lists N C) (i : ℕ) : Meter ℕ :=
  let j := (s.filter (· < i)).card
  (if i ∈ s then if hj : j < N then (v.val ⟨j,hj⟩).val else 0 else 0,
    4*s.card + 8)

theorem scan_val {N C : ℕ} (s : Finset ℕ) (v : ListCode.Lists N C) (i : ℕ) :
    (scan s v i).1 = unpack s v i := by
  by_cases hi : i ∈ s
  · simp only [scan,unpack,hi,if_true,dif_pos,rank_eq s hi]
  · simp [scan,unpack,hi]

def width (m : ℕ) := 2^m+1

theorem width_pos (m : ℕ) : 1 ≤ width m := Nat.succ_pos _

theorem marks_le (m k : ℕ) : Full.resolution m k + 1 ≤ width m :=
  Nat.succ_le_succ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le ..))

theorem keys_le (m k e d a b : ℕ) : (pendingAt m k e d a b).card ≤ width m := by
  apply (card_le_card (below ..)).trans
  rw [card_range]
  exact marks_le m k

def readMark {m : ℕ} (e a : ℕ) (c : Contents m) (k d : ℕ)
    (p : Fin 96) (i : Fin 3) (v : ℕ) : Meter ℕ :=
  if hk : k < Full.cap m then
    if hd : d ≤ k+(m-k/2) then
      let s := pendingAt m k e d a (pick k 0 p i)
      let f := scan s (slice (c p i) ⟨k,hk⟩ d hd) v
      (f.1,f.2 + 64*(Full.resolution m k+1) + 128)
    else (0,16)
  else (0,16)

theorem readMark_val {m : ℕ} (e a : ℕ) (c : Contents m) (k d : ℕ)
    (p : Fin 96) (i : Fin 3) (v : ℕ) :
    (readMark e a c k d p i v).1 = Packets.read e a c k d p i v := by
  unfold readMark Packets.read
  split_ifs <;> first | exact scan_val .. | rfl

theorem readMark_le {m : ℕ} (e a : ℕ) (c : Contents m) (k d : ℕ)
    (p : Fin 96) (i : Fin 3) (v : ℕ) :
    (readMark e a c k d p i v).2 ≤ 256 * width m := by
  have := keys_le m k e d a (pick k 0 p i)
  have := marks_le m k
  have := width_pos m
  unfold readMark
  split_ifs <;> simp only [scan] <;> omega

end IntervalSums.Enumerate.Local
