/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit lengths of the selected lists

The cheaper rank bound can be determined directly on the binary
fields before constructing either list. Both bounds concern the
actual list widths of the executable constructions.
-/

namespace IntervalSums.Machine.VectorBudget
open CutParameters CutSize Lower

variable {N m d u q : Nat} {ε : Rat}

theorem finite_eq (m d u q : Nat) (ε : Rat) :
    finiteWidth m d u q ε = CutPaths.bits m d (height u) (resolution ε) (((ε:ℝ)/4)^q) := by
  rw [finiteWidth,CutConstruct.width_eq,CutDyadic.height_eq,CutDyadic.resolution_eq]
  push_cast
  rfl

theorem uniform_eq (u : Nat) (ε : Rat) :
    uniformWidth u ε = CutUniform.bits u (height u) (2^resolution ε) := by
  rw [uniformWidth,CutDyadic.height_eq,CutDyadic.resolution_eq]

theorem finite_bits_le (m d u q : Nat) (he : 0 < ε) (h1 : ε ≤ 1) :
    (finiteWidth m d u q ε:ℝ) ≤
      (32/(ε:ℝ)) * rankBound m d (height u) (resolution ε) q := by
  rw [finite_eq]
  exact finite_bits _ _ _ _ (by exact_mod_cast he) (by exact_mod_cast h1)

theorem uniform_bits_le (u : Nat) (he : 0 < ε) (h1 : ε ≤ 1) :
    (uniformWidth u ε:ℝ) ≤ (32/(ε:ℝ)) * (((height u + 1)*height u:Nat):ℝ) := by
  rw [uniform_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]
  exact uniform_bits _ (by exact_mod_cast he) (by exact_mod_cast h1)

theorem selected_bits (m d u q : Nat) (he : 0 < ε) (h1 : ε ≤ 1) :
    (width m d u q ε:ℝ) ≤ (32/(ε:ℝ)) *
      (min (rankBound m d (height u) (resolution ε) q) ((height u+1)*height u):Nat) := by
  unfold width useFinite
  rw [CutDyadic.height_eq,CutDyadic.resolution_eq]
  split
  next h =>
    rw [min_eq_left h]
    exact finite_bits_le _ _ _ _ he h1
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    exact uniform_bits_le _ he h1

theorem finite_digits (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (he : 0 < ε) (h1 : ε ≤ 1) :
    Digits N (finiteWidth m d u q ε) (1/(ε:ℝ)) (term d q (1/(ε:ℝ))) :=
  digits_of_rank (by exact_mod_cast he) (finite_bits_le _ _ _ _ he h1)
    (rank_le hN hu hm hd hq (by exact_mod_cast he) (by exact_mod_cast h1))

theorem uniform_digits (hN : 2 ≤ N) (hu : u ≤ N) (he : 0 < ε) (h1 : ε ≤ 1) :
    Digits N (uniformWidth u ε) (1/(ε:ℝ)) (logTwo N) :=
  digits_of_rank (by exact_mod_cast he) (uniform_bits_le _ he h1) (full_rank_le hN hu)

theorem selected_digits (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (he : 0 < ε) (h1 : ε ≤ 1) :
    Digits N (width m d u q ε) (1/(ε:ℝ))
      (min (term d q (1/(ε:ℝ))) (logTwo N)) :=
  digits_best hN hu hm hd hq (by exact_mod_cast he) (by exact_mod_cast h1)
    (selected_bits _ _ _ _ he h1)

end IntervalSums.Machine.VectorBudget
