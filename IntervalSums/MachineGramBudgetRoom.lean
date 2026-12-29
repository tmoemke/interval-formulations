/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetBatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform width bounds before the header tests

The existential exponent here bounds rejected choices as well.
A tape program can pay for a loop using any fixed power of 2^u.
-/

namespace IntervalSums.Machine.GramLP
open Lower Upper Signed.Gram Signed.Gram.Parameters Candidates

variable {ι : Type} {n N R : ι → ℕ} {p : ι → Power} {ε : ι → ℚ}

theorem bLocalRoom (hn : ∀ i, 2 ≤ n i) (hnN : ∀ i, n i ≤ N i)
    (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hN : Bound R N)
    (hs : ∀ i, Parameters.useLocal (p i) (n i) (1/ε i) = true) :
    ∃ u : ι → ℕ, Bound R (fun i => 2^u i) ∧ ∀ i,
      Room (n i) (depth 17 (1/ε i)) (order (p i) (n i) (1/ε i)) (N i) (1/(ε i:ℝ)) (u i) false := by
  obtain ⟨C,hC⟩ := local_room 17
  have hc (i : ι) := local_case _ _ ((one_le_div (he i)).mpr (h1 i)) (hs i)
  simp only [Rat.cast_div,Rat.cast_one] at hc
  choose u hu' ht using fun i => hC (p i).real (n i) (N i) (1/(ε i:ℝ)) (hn i) (hnN i)
    ((one_le_div (by exact_mod_cast he i)).mpr (by exact_mod_cast h1 i)) (hc i)
  refine ⟨u,bTarget C hn hnN he h1 hu hN ?_,fun i => ?_⟩
  · intro i
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hu' i)
  rw [depth_real (he i),order_real _ _ (he i)]
  exact ht i

theorem bCodedRoom (hn : ∀ i, 2 ≤ n i) (hnN : ∀ i, n i ≤ N i)
    (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hN : Bound R N)
    (hs : ∀ i, Parameters.useLocal (p i) (n i) (1/ε i) = false) :
    ∃ u : ι → ℕ, Bound R (fun i => 2^u i) ∧ ∀ i,
      Room (n i) (depth 17 (1/ε i)) (order .infty (n i) (1/ε i)) (N i) (1/(ε i:ℝ)) (u i) true := by
  obtain ⟨C,hC⟩ := coded_room 17
  have hc (i : ι) := coded_case _ _ ((one_le_div (he i)).mpr (h1 i)) (hs i)
  simp only [Rat.cast_div,Rat.cast_one] at hc
  choose u hu' ht using fun i => hC (p i).real (n i) (N i) (1/(ε i:ℝ)) (hn i) (hnN i)
    ((one_le_div (by exact_mod_cast he i)).mpr (by exact_mod_cast h1 i)) (hc i)
  refine ⟨u,bTarget C hn hnN he h1 hu hN ?_,fun i => ?_⟩
  · intro i
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hu' i)
  rw [depth_real (he i),order_real _ _ (he i)]
  exact ht i

end IntervalSums.Machine.GramLP
