/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing and charging the two branches of the vector formulation

The comparison uses only binary arithmetic on rank bounds. The
possibly very large power of the accuracy is formed only on the
finite branch, where the exponent cannot exceed the slot height.
-/

namespace IntervalSums.Machine.VectorBudget
open Dyadic

def finiteWidth (m d u q : Nat) (ε : Rat) :=
  CutConstruct.width m d (CutDyadic.height u) (CutDyadic.resolution ε) ((ε/4)^q)

def uniformWidth (u : Nat) (ε : Rat) :=
  CutUniform.bits u (CutDyadic.height u) (2^CutDyadic.resolution ε)

abbrev useFinite (m d u q : Nat) (ε : Rat) :=
  CutParameters.rankBound m d (CutDyadic.height u) (CutDyadic.resolution ε) q ≤
    (CutDyadic.height u+1)*CutDyadic.height u

def width (m d u q : Nat) (ε : Rat) :=
  if useFinite m d u q ε then finiteWidth m d u q ε else uniformWidth u ε

def budget (x : Tape) (u m d B : Nat) :=
  solverSize x u m d + ((u+1)*2^B)^d

theorem resolution_pos {ε : Rat} (he : 0 < ε) (h1 : ε ≤ 1) :
    1 ≤ CutDyadic.resolution ε := by
  by_contra! h
  have hh : CutDyadic.resolution ε = 0 := by omega
  rw [CutDyadic.resolution_eq] at hh
  have h8 := CutParameters.resolution_lower (ε:ℝ)
  rw [hh,pow_zero,div_le_iff₀ (by exact_mod_cast he),one_mul] at h8
  have ha : (ε:ℝ) ≤ 1 := by exact_mod_cast h1
  linarith

theorem q_le {m d u q : Nat} {ε : Rat} (he : 0 < ε) (h1 : ε ≤ 1)
    (h : useFinite m d u q ε) : q ≤ CutDyadic.height u := by
  have hl := resolution_pos he h1
  have hh : q ≤ CutDyadic.resolution ε * (q+1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hl)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (CutDyadic.height u))
  refine le_trans ?_ h
  unfold CutParameters.rankBound
  exact (Nat.mul_le_mul_left _ (show q ≤ 7 + (CutDyadic.resolution ε * (q+1) +
    CutParameters.height d) by omega)).trans (Nat.le_add_left _ _)

theorem height_le (u : Nat) : CutDyadic.height u ≤ u+1 := by
  unfold CutDyadic.height
  by_cases hu : u = 0
  · subst u; decide
  have h := (Nat.log2_lt hu).mpr (show u < 2^u from Nat.lt_two_pow_self)
  omega

variable {ι : Type} (x : ι → Tape) (u m d B : ι → Nat)

theorem budgetSize :
    Bound (fun i => budget (x i) (u i) (m i) (d i) (B i))
      (fun i => solverSize (x i) (u i) (m i) (d i)) :=
  (Bound.base _).mono (fun _ => Nat.le_add_right _ _)

theorem budgetShort :
    Short (fun i => budget (x i) (u i) (m i) (d i) (B i)) x :=
  (budgetSize x u m d B).mono (fun _ => Nat.le_add_right _ _)

theorem budgetSlots :
    Bound (fun i => budget (x i) (u i) (m i) (d i) (B i)) u :=
  (budgetSize x u m d B).mono (fun _ => by unfold solverSize structuralSize; omega)

theorem budgetCount :
    Bound (fun i => budget (x i) (u i) (m i) (d i) (B i))
      (fun i => ((u i + 1)*2^(B i))^(d i)) :=
  (Bound.base _).mono (fun _ => Nat.le_add_left _ _)

theorem budgetList (hd : ∀ i, 1 ≤ d i) :
    Bound (fun i => budget (x i) (u i) (m i) (d i) (B i)) (fun i => 2^(B i)) :=
  (budgetCount x u m d B).mono (fun i =>
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_self_pow (by have := hd i; omega) _))

theorem budgetQ (ε : ι → Rat) (q : ι → Nat) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (h : ∀ i, useFinite (m i) (d i) (u i) (q i) (ε i)) :
    Bound (fun i => budget (x i) (u i) (m i) (d i) (B i)) q :=
  ((budgetSlots x u m d B).inc 1).mono (fun i =>
    (q_le (he i) (h1 i) (h i)).trans (height_le _))

end IntervalSums.Machine.VectorBudget
