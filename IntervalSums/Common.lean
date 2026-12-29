/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Lift
public import IntervalSums.MixedNorm
public import IntervalSums.Optimization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common formulation before compression

These columns index all permitted word and rank pairs. The rows are
individual mean penalties. The projection works for all query weights
and all exponents at once. The number of columns may be exponential
in the word length. Replacing the columns by local tables at the size
claimed in Theorem 1 is a separate problem.
-/
namespace IntervalSums.Columns
open Finset Classical Optimization Lift
noncomputable section

variable {n : ℕ} {A S I D : Type} [Fintype I] (P : Instance n A S I D) {ε : ℝ}
    (U : Scale.Reduction n (Scale.scales P) (ε/2))

local instance rankFinite (n H : ℕ) : Fintype (RankData n H) := rankFintype n H

abbrev Column := {z : Word n A × RankData n U.H // Optimization.Feasible P U z.1 z.2}

def label (z : Column P U) : AcceptedWord P := ⟨z.val.1,z.property.1⟩

def exactScores (z : Column P U) := P.value z.val.1

def marginal (z : Column P U) := letters z.val.1

def score (m : ℕ) (z : Column P U) := z.val.2.full P (Scale.levels P U) m

def system (m : ℕ) : Lift (Column P U) D where
  row d z := Shift.penalty U.H (RankData.level P (Scale.levels P U) d)
    (Full.cap m) (z.val.2.center P d) (2^m)
  rhs _ := 324 / 2^m

theorem pointwise (hu : Scale.Certified P U) (m : ℕ) (z : Column P U) (d : D) :
    |exactScores P U z d - score P U m z d| ≤ 3 * ε / 16 + (system P U m).row d z := by
  obtain ⟨_, G, hp, hx⟩ := z.property
  simp only [exactScores, score, system, hx]
  exact (abs_sub_le _ ((Scale.decoded hp).checked P (Scale.levels P U) d) _).trans
    (add_le_add ((hu.sound _ G hp d).trans (by linarith))
      ((Scale.decoded hp).full_dist P (Scale.levels P U) m d))

variable [Fintype A]

/-- Each accepted word admits a single distribution satisfying all rows.
Every feasible distribution, evaluated at the true scores, is a point
of the original hull. -/
theorem projection (hu : Scale.Certified P U) (m : ℕ) :
    (system P U m).proj (fun z => (marginal P U z,exactScores P U z)) = jointHull P := by
  apply (system P U m).exact_of_columns (features P) (label P U)
  intro x
  choose tree pass rank using fun c : Fin (2^U.H) => hu.exact x.1 c.val c.isLt
  let g (c : Fin (2^U.H)) : Column P U :=
    ⟨(x.1, Scale.decoded (pass c)), x.2, tree c, pass c, rfl⟩
  apply (system P U m).of_samples g (fun _ => 1 / 2^U.H) (by intros; positivity)
    _ _ _ _ (fun _ => rfl)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  · intro d
    let h := RankData.level P (Scale.levels P U) d
    let R := (Scale.ranks P U x.1).center P d
    let f (c : ℕ) := Shift.penalty U.H h (Full.cap m) (R+c) (2^m)
    have he (c : Fin (2 ^ U.H)) : (system P U m).row d (g c) = f c.val := by
      simp only [system, g, RankData.center, rank, f, R, h]
    simp_rw [he]
    rw [← mul_sum, Fin.sum_univ_eq_sum_range f, one_div, inv_mul_le_iff₀ (by positivity)]
    exact Shift.sum_penalty_le U.H h (Full.cap m) R (by positivity)

/-- Use the same distribution in both projections. -/
theorem mean_bound (hu : Scale.Certified P U) (m : ℕ)
    (p : Column P U → ℝ) (hp : (system P U m).Feasible p) (d : D) :
    |(mean p (fun z => (marginal P U z,exactScores P U z))).2 d -
      (mean p (fun z => (marginal P U z,score P U m z))).2 d| ≤
      3 * ε / 16 + 324 / 2^m := by
  apply ((system P U m).mean_dist hp _ _ _ d).trans
  apply (sum_le_sum (s := univ) (fun z _ =>
    mul_le_mul_of_nonneg_left (pointwise P U hu m z d) (hp.nonneg z))).trans
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp.total, one_mul]
  exact add_le_add le_rfl (hp.bound d)

def polytope (m : ℕ) := (system P U m).proj (fun z => (marginal P U z,score P U m z))

theorem error_budget {m : ℕ} (hm : (2:ℝ)^19 ≤ 2^m * ε) :
    3 * ε / 16 + 324 / 2^m + 57600 / 2^m ≤ ε := by
  have ha : (57924 : ℝ) / 2^m ≤ 13 * ε / 16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  simp only [div_eq_mul_inv] at ha ⊢
  linarith

variable [Nonempty I] [Fintype D]

theorem common (hu : Scale.Certified P U) (he : 0 < ε) {m : ℕ} (hm : (2:ℝ)^19 ≤ 2^m * ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (p : Mixed.Exponent) :
    Mixed.Approx (fun d => (P.addr d).index) μ p ε (jointHull P) (polytope P U m) := by
  have hb : 3 * ε / 16 + 324 / 2^m ≤ ε :=
    (le_add_of_nonneg_right (by positivity)).trans (error_budget hm)
  rw [← projection P U hu m]
  constructor
  · apply (system P U m).partners (marginal P U) (exactScores P U) (score P U m)
      (fun z z' => Mixed.primal (fun d => (P.addr d).index) μ p (z - z') ≤ ε)
    exact fun w hw => Mixed.primal_le_uniform _ hμ hs p he.le fun d =>
      (mean_bound P U hu m w hw d).trans hb
  · apply (system P U m).partners (marginal P U) (score P U m) (exactScores P U)
      (fun z z' => Mixed.primal (fun d => (P.addr d).index) μ p (z - z') ≤ ε)
    intro w hw
    apply Mixed.primal_le_uniform _ hμ hs p he.le
    intro d
    rw [Pi.sub_apply, abs_sub_comm]
    exact (mean_bound P U hu m w hw d).trans hb

/-- This is the two-sided conclusion without the compact size bound.
The columns and rows are fixed before any weights, exponents or objectives. -/
theorem simultaneous (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ U : Scale.Reduction n (Scale.scales P) (ε/2), Scale.Certified P U ∧
      ∀ μ : I → ℝ, (∀ i, 0 < μ i) → ∑ i, μ i = 1 → ∀ p : Mixed.Exponent,
        Mixed.Approx (fun d => (P.addr d).index) μ p ε (jointHull P)
          (polytope P U (exponent ε)) := by
  obtain ⟨U,hu⟩ := Scale.checked_reduction P hn (by positivity : 0 < ε/2) (by linarith)
  exact ⟨U,hu,common P U hu he (resolution_bound he)⟩

end
end IntervalSums.Columns
