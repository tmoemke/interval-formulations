/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorSublist

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Finite checks for the shape constraints

At a level containing t cells it suffices to allocate floor(q/t)
marks to each cell. At least one of the proposed multiplicities is
no greater, so that this uniform allocation succeeds whenever the
existential test does.
-/
namespace IntervalSums.Anchor
open Finset

theorem splitLevel_iff (q s D j t : ℕ) :
    SplitLevel q s D j t ↔ t ≤ s ∧ (t = 0 ∨ D^4 < q/t ∧ 2^j < (q/t)^(D-1)) := by
  constructor
  · intro h
    refine ⟨h.selected,?_⟩
    by_cases ht : t = 0
    · exact Or.inl ht
    obtain ⟨v,hv,hv'⟩ := h.groups
    have hm : ∃ i, v i ≤ q/t := by
      by_contra! h
      have hh := (sum_le_sum (s:=univ) (fun i _ =>
        Nat.succ_le_of_lt (h i))).trans hv
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at hh
      exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr hh)
    obtain ⟨i,hi⟩ := hm
    exact Or.inr ⟨(hv' i).1.trans_le hi,(hv' i).2.trans_le (Nat.pow_le_pow_left hi _)⟩
  rintro ⟨ht,rfl|h⟩
  · exact SplitLevel.zero ..
  refine ⟨ht,fun _ => q/t,?_,fun _ => h⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_div_le _ _

theorem splitLevel_bounded (q s D j t : ℕ) :
    SplitLevel q s D j t ↔ t ≤ s ∧ (t = 0 ∨ D^4 < q/t ∧ 2^j < (q/t)^min (D-1) q) := by
  rw [splitLevel_iff]
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  apply and_congr_right
  intro h
  have he := ((Nat.le_self_pow (by decide : 4 ≠ 0) D).trans h.le).trans (Nat.div_le_self q t)
  rw [min_eq_left (by omega : D-1 ≤ q)]

instance split_level_decidable (q s D j t : ℕ) : Decidable (SplitLevel q s D j t) :=
  decidable_of_iff _ (splitLevel_bounded q s D j t).symm

namespace Shape

def pruned : (x : Shape) → Decidable x.Pruned
  | .leaf _ => isTrue trivial
  | .fork l r => by
    letI := pruned l
    letI := pruned r
    rw [Pruned]
    infer_instance

theorem level_zero (x : Shape) (i : ℕ) (hi : x.height ≤ i) : x.level i = 0 := by
  induction x generalizing i with
  | leaf => rfl
  | fork l r hl hr =>
    rw [height] at hi
    cases i
    · omega
    rw [level,hl _ (by omega),hr _ (by omega)]

def Valid (a s D : ℕ) (l r : Shape) :=
  l.marks + r.marks = s ∧ l.Pruned ∧ r.Pruned ∧
    ∀ j, SplitLevel (2^a) s D j (l.level (a+j) + r.level (a+j))

theorem valid_iff (a s D : ℕ) (l r : Shape) :
    Valid a s D l r ↔ l.marks + r.marks = s ∧ l.Pruned ∧ r.Pruned ∧
      ∀ j ∈ range (max l.height r.height), SplitLevel (2^a) s D j (l.level (a+j) + r.level (a+j)) := by
  simp only [Valid]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine ⟨fun h j _ => h j,fun h j => ?_⟩
  by_cases hj : j < max l.height r.height
  · exact h j (mem_range.mpr hj)
  rw [level_zero _ _ (by omega),level_zero _ _ (by omega)]
  exact SplitLevel.zero ..

instance valid_decidable (a s D : ℕ) (l r : Shape) : Decidable (Valid a s D l r) := by
  letI := pruned l
  letI := pruned r
  exact decidable_of_iff _ (valid_iff a s D l r).symm

end Shape
end IntervalSums.Anchor
