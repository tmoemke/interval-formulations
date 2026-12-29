/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonSearch
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Pivot errors under local pair marginals

The laws below may be unnormalized. We condition on a seed and an
entire search transcript. Each raw position only has to admit an
ordered coupling with each of its bounding ancestors. The proof never
requires a joint distribution on all the positions.
-/

namespace IntervalSums.Comparison
open Finset
noncomputable section
open Classical

variable {d m U n : ℕ} {hU : 0 < U}

def mass (w : Number d → ℝ) (P : Number d → Prop) := ∑ y, if P y then w y else 0

theorem mass_nonneg {w : Number d → ℝ} (hw : ∀ y, 0 ≤ w y) (P : Number d → Prop) :
    0 ≤ mass w P := sum_nonneg fun y _ => by split; exact hw y; exact le_rfl

theorem mass_union {w : Number d → ℝ} (hw : ∀ y, 0 ≤ w y)
    {P Q R : Number d → Prop} (h : ∀ y, 0 < w y → P y → Q y ∨ R y) :
    mass w P ≤ mass w Q + mass w R := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rcases (hw y).eq_or_lt with he|hp
  · simp [← he]
  have := h y hp
  split_ifs <;> first | linarith | tauto

/-- Pair marginals at raw positions. -/
structure Coupling (w v : Number d → ℝ) where
  joint : Number d → Number d → ℝ
  pos : ∀ x y, 0 ≤ joint x y
  order : ∀ x y, 0 < joint x y → x ≤ y
  left : ∀ x, ∑ y, joint x y = w x
  right : ∀ y, ∑ x, joint x y = v y

theorem Coupling.transfer {w v : Number d → ℝ} (C : Coupling w v) {P Q : Number d → Prop}
    (h : ∀ x y, x ≤ y → P x → Q y) : mass w P ≤ mass v Q := by
  unfold mass
  simp_rw [← C.left,← C.right,ite_sum_zero]
  rw [sum_comm (s := (univ : Finset (Number d)))]
  apply sum_le_sum
  intro y _
  refine sum_le_sum fun x _ => ?_
  rcases (C.pos x y).eq_or_lt with he|hp
  · simp [← he]
  have := h x y (C.order x y hp)
  split_ifs <;> first | linarith | tauto

theorem Coupling.flip {w v : Number d → ℝ} (C : Coupling w v) (P Q : Number d → Prop)
    (h : ∀ x y, x ≤ y → P y → Q x) : mass v P ≤ mass w Q := by
  unfold mass
  simp_rw [← C.left,← C.right,ite_sum_zero]
  rw [sum_comm (s := (univ : Finset (Number d)))]
  apply sum_le_sum
  intro x _
  refine sum_le_sum fun y _ => ?_
  rcases (C.pos x y).eq_or_lt with he|hp
  · simp [← he]
  have := h x y (C.order x y hp)
  split_ifs <;> first | linarith | tauto

/-- Follow one erroneous bound from a pivot to a strictly earlier
pivot until only single-position errors remain. -/
theorem propagate {depth : Fin n → ℕ} {e b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, e i ≤ b i ∨ ∃ j, depth j < depth i ∧ e i ≤ b i + e j) (i : Fin n) :
    e i ≤ ∑ j, b j := by
  have aux (r : ℕ) (u : Fin n) (hu : depth u < r) :
      e u ≤ ∑ j ∈ univ.filter (fun j => depth j < r), b j := by
    induction r using Nat.strong_induction_on generalizing u with
    | ind r ih =>
      cases r with
      | zero => omega
      | succ r =>
        let s := univ.filter (fun j => depth j < r+1)
        have hm : u ∈ s := mem_filter.mpr ⟨mem_univ _,hu⟩
        rcases h u with he|⟨j,hj,he⟩
        · exact he.trans (single_le_sum (f := b) (fun j _ => hb j) hm)
        have he' := ih (depth u) hu j hj
        change e u ≤ ∑ j ∈ s, b j
        rw [← add_sum_erase _ _ hm]
        apply he.trans
        apply add_le_add le_rfl
        apply he'.trans
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hb j)
        intro v hv
        have hv' := (mem_filter.mp hv).2
        exact mem_erase.mpr ⟨fun h => by subst v; omega,
          mem_filter.mpr ⟨mem_univ _,hv'.trans hu⟩⟩
  exact (aux (depth i+1) i (Nat.lt_succ_self _)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hb j))

/-- For each pivot, the left and right limits are the outer endpoints
or come from an earlier pivot on the appropriate side. A good seed need only
produce the true bin clipped to this range. The search order can be
different for each descriptor. -/
structure Clipped (B : Bins d m) (t : Seed U hU) (n : ℕ) where
  low : Fin n → ℕ
  high : Fin n → ℕ
  depth : Fin n → ℕ
  guess : Fin n → ℕ
  w : Fin n → Number d → ℝ
  pos : ∀ i y, 0 ≤ w i y
  range : ∀ i, low i ≤ high i ∧ high i ≤ m
  left : ∀ i, low i = 0 ∨ ∃ j, depth j < depth i ∧ low i = guess j ∧
    Nonempty (Coupling (w j) (w i))
  right : ∀ i, high i = m ∨ ∃ j, depth j < depth i ∧ high i = guess j ∧
    Nonempty (Coupling (w i) (w j))
  clip : ∀ i y, 0 < w i y → t ∉ B.bad hU y →
    guess i = max (low i) (min (high i) (B.bin y))

namespace Clipped

variable {B : Bins d m} {t : Seed U hU} (z : Clipped B t n)

def risk (i : Fin n) := mass (z.w i) (fun y => t ∈ B.bad hU y)

def error (i : Fin n) := mass (z.w i) (fun y => B.bin y ≠ z.guess i)

theorem risk_nonneg (i) : 0 ≤ z.risk i := mass_nonneg (z.pos i) _

theorem underestimate (i : Fin n) :
    mass (z.w i) (fun y => z.guess i < B.bin y) ≤ ∑ j, z.risk j := by
  apply propagate (depth := z.depth)
    (e := fun i => mass (z.w i) (fun y => z.guess i < B.bin y)) z.risk_nonneg
  intro u
  have he : mass (z.w u) (fun y => z.guess u < B.bin y) ≤
      z.risk u + mass (z.w u) (fun y => z.high u < B.bin y) := by
    refine mass_union (z.pos u) fun y hy h => or_iff_not_imp_left.mpr ?_
    intro ht
    rw [z.clip _ _ hy ht] at h
    omega
  rcases z.right u with h|⟨j,hj,h,⟨C⟩⟩
  · left
    simpa [mass,h,not_lt.mpr (B.bin_le _),risk] using he
  right
  refine ⟨j,hj,he.trans (add_le_add le_rfl (C.transfer ?_))⟩
  intro x y hxy h'
  rw [h] at h'
  exact h'.trans_le (B.bin_mono hxy)

theorem overestimate (i : Fin n) :
    mass (z.w i) (fun y => B.bin y < z.guess i) ≤ ∑ j, z.risk j := by
  apply propagate (depth := z.depth)
    (e := fun i => mass (z.w i) (fun y => B.bin y < z.guess i)) z.risk_nonneg
  intro u
  have he : mass (z.w u) (fun y => B.bin y < z.guess u) ≤
      z.risk u + mass (z.w u) (fun y => B.bin y < z.low u) := by
    refine mass_union (z.pos u) fun y hy h => or_iff_not_imp_left.mpr ?_
    intro ht
    rw [z.clip _ _ hy ht] at h
    omega
  rcases z.left u with h|⟨j,hj,h,⟨C⟩⟩
  · left
    simpa [mass,h,risk] using he
  right
  refine ⟨j,hj,he.trans (add_le_add le_rfl (C.flip _ _ ?_))⟩
  intro x y hxy h'
  rw [h] at h'
  exact (B.bin_mono hxy).trans_lt h'

theorem error_le (i : Fin n) : z.error i ≤ 2 * ∑ j, z.risk j := by
  rw [two_mul]
  exact (mass_union (z.pos i) (fun _ _ h => lt_or_gt_of_ne h)).trans
    (add_le_add (z.overestimate i) (z.underestimate i))

end Clipped

/-- For each pivot, the left and right limits are the outer endpoints
or come from an earlier pivot on the appropriate side. -/
structure Transcript (B : Bins d m) (t : Seed U hU) (n : ℕ) where
  low : Fin n → ℕ
  high : Fin n → ℕ
  depth : Fin n → ℕ
  guess : Fin n → ℕ
  w : Fin n → Number d → ℝ
  pos : ∀ i y, 0 ≤ w i y
  range : ∀ i, low i ≤ high i ∧ high i ≤ m
  left : ∀ i, low i = 0 ∨ ∃ j, depth j < depth i ∧ low i = guess j ∧
    Nonempty (Coupling (w j) (w i))
  right : ∀ i, high i = m ∨ ∃ j, depth j < depth i ∧ high i = guess j ∧
    Nonempty (Coupling (w i) (w j))
  search : ∀ i y, 0 < w i y →
    guess i = locate (fun b => less t (B.cut b) (truthful t y)) (low i) (high i)

namespace Transcript

variable {B : Bins d m} {t : Seed U hU} (z : Transcript B t n)

def risk (i : Fin n) := mass (z.w i) (fun y => t ∈ B.bad hU y)

def error (i : Fin n) := mass (z.w i) (fun y => B.bin y ≠ z.guess i)

theorem risk_nonneg (i) : 0 ≤ z.risk i := mass_nonneg (z.pos i) _

theorem clip {i : Fin n} {y : Number d} (hp : 0 < z.w i y) (ht : t ∉ B.bad hU y) :
    z.guess i = max (z.low i) (min (z.high i) (B.bin y)) := by
  rw [z.search i y hp]
  exact locate_correct (z.range i).1 (z.range i).2 (fun _ hb hu => B.good ht hb hu)

/-- The comparison search supplies the weaker good-seed property. -/
def toClipped : Clipped B t n where
  low := z.low
  high := z.high
  depth := z.depth
  guess := z.guess
  w := z.w
  pos := z.pos
  range := z.range
  left := z.left
  right := z.right
  clip _ _ := z.clip

theorem underestimate (i : Fin n) :
    mass (z.w i) (fun y => z.guess i < B.bin y) ≤ ∑ j, z.risk j :=
  z.toClipped.underestimate i

theorem overestimate (i : Fin n) :
    mass (z.w i) (fun y => B.bin y < z.guess i) ≤ ∑ j, z.risk j :=
  z.toClipped.overestimate i

theorem error_le (i : Fin n) : z.error i ≤ 2 * ∑ j, z.risk j :=
  z.toClipped.error_le i

end Transcript
end
end IntervalSums.Comparison
