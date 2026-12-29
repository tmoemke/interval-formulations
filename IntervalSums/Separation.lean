/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Reuse
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Separation for the mixed error ball

The primal ball is closed and convex. Separation of a point from the
Minkowski enlargement, together with the sharp dual formula, proves the
converse from objective guarantees. Only linear functionals on the letters
are required for that converse.
-/
namespace IntervalSums.Mixed
open Finset
open scoped Pointwise
noncomputable section
open Classical

variable {I D E : Type} [Fintype I] [Nonempty I] [Fintype D]
    (query : D → I) {μ : I → ℝ} (p : Exponent)

theorem outer_add (hμ : ∀ i, 0 < μ i) {x y : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    outer μ p (x + y) ≤ outer μ p x + outer μ p y := by
  cases p with
  | one => simp [outer, mul_add, sum_add_distrib]
  | infty => exact max_le _ fun i => add_le_add (at_le_max x i) (at_le_max y i)
  | finite p hp =>
    have hp' := zero_lt_one.trans hp
    have H := Real.Lp_add_le_of_nonneg univ (f := scale μ p x) (g := scale μ p y) hp.le
      (fun i _ => scale_nonneg hμ _ hx i) (fun i _ => scale_nonneg hμ _ hy i)
    simp only [outer, ← scale_sum hμ hp' hx, ← scale_sum hμ hp' hy,
      ← scale_sum hμ hp' (x := x + y) (fun i => add_nonneg (hx i) (hy i))]
    simpa only [scale, Pi.add_apply, mul_add] using H

theorem primal_add (hμ : ∀ i, 0 < μ i) (z u : D → ℝ) :
    primal query μ p (z + u) ≤ primal query μ p z + primal query μ p u := by
  refine le_trans (outer_mono hμ p (delta_nonneg query (z + u)) ?_)
    (outer_add p hμ (delta_nonneg query z) (delta_nonneg query u))
  intro i
  apply delta_le query (add_nonneg (delta_nonneg query z i) (delta_nonneg query u i))
  rintro d rfl
  exact (abs_add_le _ _).trans (add_le_add (abs_le_delta query z d) (abs_le_delta query u d))

omit [Fintype I] [Nonempty I] in
theorem delta_smul (t : ℝ) (z : D → ℝ) (i : I) :
    delta query (t • z) i = |t| * delta query z i := by
  have he : ∀ j, test query (t • z) i j = |t| * test query z i j := by
    rintro (_|d)
    · simp [test]
    · simp [test, mul_ite, abs_mul]
  apply le_antisymm
  · apply max_le
    intro j
    rw [he]
    exact mul_le_mul_of_nonneg_left (at_le_max (test query z i) j) (abs_nonneg _)
  · obtain ⟨j, hj⟩ := max_attained (test query z i)
    change |t| * maxOf (test query z i) ≤ _
    rw [← hj, ← he]
    exact at_le_max _ j

theorem primal_smul (hμ : ∀ i, 0 < μ i) (t : ℝ) (z : D → ℝ) :
    primal query μ p (t • z) = |t| * primal query μ p z := by
  have he : delta query (t • z) = fun i => |t| * delta query z i :=
    funext (delta_smul query t z)
  rw [primal, primal, he, outer_mul hμ p (abs_nonneg t) (delta_nonneg query z)]

theorem primal_zero (hμ : ∀ i, 0 < μ i) : primal query μ p 0 = 0 := by
  simpa using primal_smul query p hμ 0 0

theorem primal_eq_zero (hμ : ∀ i, 0 < μ i) {z : D → ℝ} :
    primal query μ p z = 0 ↔ z = 0 := by
  refine ⟨fun hz => ?_, fun hz => hz ▸ primal_zero query p hμ⟩
  ext d
  have h := dot_le query hμ p (Pi.single d 1) z
  simpa [hz, Pi.single_apply, ite_mul] using h

theorem primal_dist_le (hμ : ∀ i, 0 < μ i) (hsum : ∑ i, μ i = 1) (z u : D → ℝ) :
    dist (primal query μ p z) (primal query μ p u) ≤ dist z u := by
  have H (a b : D → ℝ) : primal query μ p a - primal query μ p b ≤ dist a b := by
    have h := primal_add query p hμ (a-b) b
    rw [sub_add_cancel] at h
    apply le_trans (sub_le_iff_le_add.mpr h)
    apply primal_le_uniform query hμ hsum p dist_nonneg
    intro d
    simpa only [Pi.sub_apply, Real.dist_eq] using dist_le_pi_dist a b d
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨H z u, (H u z).trans_eq (dist_comm _ _)⟩

theorem primal_continuous (hμ : ∀ i, 0 < μ i) (hsum : ∑ i, μ i = 1) :
    Continuous (primal query μ p) :=
  Metric.continuous_iff.mpr fun b ε hε =>
    ⟨ε, hε, fun a ha => (primal_dist_le query p hμ hsum a b).trans_lt ha⟩

theorem primal_ball_convex (hμ : ∀ i, 0 < μ i) (ε : ℝ) :
    Convex ℝ {z | primal query μ p z ≤ ε} := by
  intro z hz u hu a b ha hb hab
  refine le_trans (primal_add query p hμ (a • z) (b • u)) ?_
  rw [primal_smul query p hμ, primal_smul query p hμ, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hu hb)).trans_eq
    (by rw [← add_mul, hab, one_mul])

section Letters
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q : Set (E × (D → ℝ))} {ε : ℝ}

def errorBall (query : D → I) (μ : I → ℝ) (p : Exponent) (ε : ℝ) :
    Set (E × (D → ℝ)) := {0} ×ˢ {z | primal query μ p z ≤ ε}

variable {query p}

omit [NormedSpace ℝ E] in
theorem covers_iff_subset : Covers query μ p ε P Q ↔ P ⊆ Q + errorBall query μ p ε := by
  constructor
  · rintro h ⟨e,v⟩ hv
    obtain ⟨u,hu,he⟩ := h e v hv
    exact Set.mem_add.mpr ⟨(e,u),hu,(0,v-u),⟨rfl,he⟩,by simp⟩
  · intro h e v hv
    obtain ⟨⟨e',u⟩,hu,⟨e₀,z⟩,⟨he,hz⟩,heq⟩ := Set.mem_add.mp (h hv)
    change e₀ = 0 at he
    subst e₀
    change (e' + 0, u + z) = (e,v) at heq
    rw [add_zero] at heq
    cases heq
    exact ⟨u,hu,by simpa using (show primal query μ p z ≤ ε from hz)⟩

theorem objective_repr (F : (E × (D → ℝ)) →L[ℝ] ℝ) :
    ∃ (c : E →L[ℝ] ℝ) (w : D → ℝ), ∀ x, F x = objective c w x := by
  let c := F.comp (ContinuousLinearMap.inl ℝ E (D → ℝ))
  let g := F.comp (ContinuousLinearMap.inr ℝ E (D → ℝ))
  refine ⟨c, fun d => g (Pi.single d 1), ?_⟩
  rintro ⟨e,v⟩
  have he : F (e,v) = c e + g v := by
    change F (e,v) = F (e,0) + F (0,v)
    rw [← map_add]
    simp
  rw [he, objective]
  dsimp only
  congr 1
  calc
    g v = ∑ d, g (Pi.single d (v d)) := by rw [← map_sum, univ_sum_single]
    _ = _ := by
      apply sum_congr rfl
      intro d _
      have h : (Pi.single d (v d) : D → ℝ) = v d • (Pi.single d 1 : D → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h, map_smul, smul_eq_mul, mul_comm]

/-- On compact nonempty sets the support value is achieved. -/
def support (P : Set (E × (D → ℝ))) (c : E →L[ℝ] ℝ) (w : D → ℝ) :=
  sSup (objective c w '' P)

theorem support_greatest (hP : IsCompact P) (hP' : P.Nonempty)
    (c : E →L[ℝ] ℝ) (w : D → ℝ) :
    IsGreatest (objective c w '' P) (support P c w) := by
  have hc : Continuous (objective c w) := by
    exact (c.continuous.comp continuous_fst).add (continuous_finsetSum univ fun d _ =>
      continuous_const.mul ((continuous_apply d).comp continuous_snd))
  obtain ⟨x,hx,hmax⟩ := hP.exists_isMaxOn hP' hc.continuousOn
  have H : IsGreatest (objective c w '' P) (objective c w x) := by
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  rw [support, H.csSup_eq]
  exact H

theorem covers_iff_support_le (hμ : ∀ i, 0 < μ i) (hsum : ∑ i, μ i = 1) (hε : 0 ≤ ε)
    (hP : IsCompact P) (hP' : P.Nonempty)
    (hQ : IsCompact Q) (hQ' : Q.Nonempty) (hcQ : Convex ℝ Q) :
    Covers query μ p ε P Q ↔ ∀ (c : E →L[ℝ] ℝ) (w : D → ℝ),
      support P c w ≤ support Q c w + ε * dual query μ p w := by
  constructor
  · intro h c w
    exact h.objective_le hμ c w (support_greatest hP hP' c w).isLUB
      (support_greatest hQ hQ' c w).isLUB
  · intro h
    rw [covers_iff_subset]
    intro x hx
    by_contra hn
    have hc : Convex ℝ (Q + errorBall query μ p ε) :=
      hcQ.add ((convex_singleton _).prod (primal_ball_convex query p hμ ε))
    have hcl : IsClosed (Q + errorBall query μ p ε) :=
      (isClosed_singleton.prod (isClosed_le (primal_continuous query p hμ hsum)
        continuous_const)).add_left_of_isCompact hQ
    obtain ⟨F,u,hF,hu⟩ := geometric_hahn_banach_closed_point hc hcl hn
    obtain ⟨c,w,hcw⟩ := objective_repr F
    obtain ⟨y,hy,hyw⟩ := (support_greatest hQ hQ' c w).1
    obtain ⟨z,hz,hzw⟩ := (dual_exact query hμ p w hε).1
    have hyz : y + (0,z) ∈ Q + errorBall query μ p ε :=
      Set.mem_add.mpr ⟨y, hy, (0,z), ⟨rfl,hz⟩, rfl⟩
    have he : F (y + (0,z)) = support Q c w + ε * dual query μ p w := by
      rw [map_add, hcw, hyw, hcw]
      simp only [objective, map_zero, zero_add]
      exact congrArg (support Q c w + ·) hzw
    have hle : F x ≤ F (y + (0,z)) := by
      rw [hcw, he]
      exact ((support_greatest hP hP' c w).2 ⟨x,hx,rfl⟩).trans (h c w)
    exact (hF _ hyz).not_ge (hu.le.trans hle)

/-- Equivalence of the two inclusions and the uniform objective guarantee. -/
theorem approx_iff_support_error (hμ : ∀ i, 0 < μ i) (hsum : ∑ i, μ i = 1) (hε : 0 ≤ ε)
    (hP : IsCompact P) (hP' : P.Nonempty) (hcP : Convex ℝ P)
    (hQ : IsCompact Q) (hQ' : Q.Nonempty) (hcQ : Convex ℝ Q) :
    Approx query μ p ε P Q ↔ ∀ (c : E →L[ℝ] ℝ) (w : D → ℝ),
      |support P c w - support Q c w| ≤ ε * dual query μ p w := by
  rw [Approx, covers_iff_support_le hμ hsum hε hP hP' hQ hQ' hcQ,
    covers_iff_support_le hμ hsum hε hQ hQ' hP hP' hcP]
  simp only [abs_sub_le_iff, sub_le_iff_le_add', forall_and]

end Letters
end
end IntervalSums.Mixed
