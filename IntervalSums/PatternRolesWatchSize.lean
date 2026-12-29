/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchCopies

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of a simultaneous verification context

The positions are distinct in the source catalogue. This lets us sum
the individual trace bounds over the verification and upward budgets
already present in each layer. No factor for the number of contexts
is assumed in the calculation.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e P : ℕ} {V Ω : Type}

namespace Route

def cost (P : ℕ) (u : Route m) := (Origin.row u.1 (level u)).envelope P u.1

theorem cost_bound (m P : ℕ) :
    (↑(∑ u : Route m, cost P u) : ℝ) ≤ ((family m).envelopeTables P).bits := by
  rw [Fintype.sum_sigma,Tables.bits]
  let g (k : ℕ) := (∑ i, ((family m).up k i).envelope P k) +
    ∑ i : Fin (m+1), ((family m).verify k i).envelope P k
  have he (k : Fin (Full.cap m)) :
      ∑ i : Fin (1+k.val) ⊕ Fin (m+1), cost P (m := m) ⟨k,i⟩ = g k := by
    rw [Fintype.sum_sum_type]
    rfl
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range g,Nat.cast_sum]
  apply sum_le_sum
  intro k _
  simp only [g,Tables.atDistance,AllocationFamily.envelopeTables,Nat.cast_sum,Nat.cast_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => (((family m).verify k i).envelope P k : ℝ))]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)

end Route

namespace Watch

variable (d : Watch m e P Ω V)

theorem one_card (j : V) :
    Nat.card ((d.data j).Trace (d.scope j)) ≤ 2^(4 * Route.cost P (d.slot j).2) := by
  rw [Route.cost,← d.level]
  exact verification_card (Origin.row _ (d.scope j).level) (d.data j).H (d.scope j).room

theorem count :
    Nat.card d.Transcript ≤ 2^(4 * (e * ∑ u : Route m, Route.cost P u)) := by
  letI : Fintype V := Fintype.ofInjective d.slot d.slot.injective
  have he : ∑ j, Route.cost P (d.slot j).2 ≤ e * ∑ u : Route m, Route.cost P u := by
    let f (z : Fin e × Route m) := Route.cost P z.2
    have hh := sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.image d.slot)) (f := f) (fun _ _ _ => Nat.zero_le _)
    rw [sum_image d.slot.injective.injOn,Fintype.sum_prod_type] at hh
    simp only [f,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
    exact hh
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 4 he))
  rw [Transcript,Nat.card_pi,mul_sum,← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun j _ => d.one_card j

theorem card :
    (Nat.card d.Transcript : ℝ) ≤ (2:ℝ)^(4 * ((e:ℝ) * ((family m).envelopeTables P).bits)) := by
  have he : (↑(∑ u : Route m, Route.cost P u) : ℝ) ≤ ((family m).envelopeTables P).bits :=
    Route.cost_bound _ _
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg e))
      (by norm_num : (0:ℝ) ≤ 4)))
  rw [← Nat.cast_mul,← Nat.cast_ofNat (R := ℝ) (n := 4),← Nat.cast_mul,Real.rpow_natCast]
  exact_mod_cast d.count

end Watch
end
end IntervalSums.Upper.NamedKey.PatternRoles
