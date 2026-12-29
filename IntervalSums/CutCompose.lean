/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutVector

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common path for scalar scores and vector scores

Keep the expanded arc marginals until the failure budget and the vector
estimates have been read. Only then project to the original graph. The
two error estimates use one distribution on the original paths.
-/
namespace IntervalSums.CutCompose

open Finset Lift Mixed CutVector
noncomputable section

variable {X Y E A S D I J : Type}
  {query : D → I} {μ : I → ℝ} {p : Exponent} {ε : ℝ}
  {scalar : S → J} {ν : J → ℝ} {r : Exponent} {η : ℝ}

/-- The coordinates are original marginals, scalar scores, vector scores. -/
abbrev Points (E S D : Type) := Set ((E × (S → ℝ)) × (D → ℝ))

/-- The extra constraint and both local outputs are functions of one
expanded marginal. The scalar coordinates are left untouched. -/
def project (read : A → E × (D → ℝ) × ℝ) (b : ℝ)
    (Q : Set (A × (S → ℝ))) : Points E S D :=
  {z | ∃ a, (a, z.1.2) ∈ Q ∧ (read a).2.2 ≤ b ∧
                   (read a).1 = z.1.1 ∧ (read a).2.1 = z.2}

section Exact
variable [Fintype X] [Fintype I] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup A] [Module ℝ A]

/-- A linear readout of expanded arc marginals commutes with path averaging. -/
theorem project_hull (e : X → E) (s : X → S → ℝ) (u : X → D → ℝ)
    (marg : X → A) (read : A →ₗ[ℝ] E × (D → ℝ) × ℝ)
    (bad : X → I → ℕ) (μ : I → ℝ) (b : ℝ)
    (localOutput : ∀ x, read (marg x) = (e x, u x, charge μ bad x)) :
    project read b (convexHull ℝ (Set.range fun x => (marg x, s x))) =
      (budgetLift μ bad b).proj (fun x => ((e x, s x), u x)) := by
  rw [← simplex_proj]
  have outputs (π : X → ℝ) :
      read (mean π marg) = (mean π e, mean π u, ∑ x, π x * charge μ bad x) := by
    simp only [mean, map_sum, map_smul, localOutput, Prod.smul_mk, smul_eq_mul]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have splitMean {F G : Type} [AddCommGroup F] [Module ℝ F]
      [AddCommGroup G] [Module ℝ G] (π : X → ℝ) (f : X → F) (g : X → G) :
      mean π (fun x => (f x, g x)) = (mean π f, mean π g) := by
    apply Prod.ext <;> simp only [mean, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk]
  ext ⟨⟨a,t⟩,v⟩
  constructor
  · rintro ⟨z, ⟨π,hπ,hm⟩, hb, ha, hv⟩
    rw [splitMean, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [outputs] at hb ha hv
    refine ⟨π, ⟨hπ.nonneg, hπ.total, fun _ => hb⟩, ?_⟩
    rw [splitMean, splitMean]
    exact Prod.ext (Prod.ext ha rfl) hv
  · rintro ⟨π,hπ,hm⟩
    rw [splitMean, splitMean, Prod.mk.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
    refine ⟨mean π marg, ⟨π, ⟨hπ.nonneg, hπ.total, fun t => t.elim⟩,
      splitMean π marg s⟩, ?_⟩
    rw [outputs]
    exact ⟨hπ.bound (),rfl,rfl⟩

end Exact

variable [Fintype I] [Nonempty I] [Fintype D]
    [Fintype J] [Nonempty J] [Fintype S]

/-- A directed comparison with both errors at the same partner. -/
def JointCover (scalar : S → J) (ν : J → ℝ) (r : Exponent) (η : ℝ)
    (query : D → I) (μ : I → ℝ) (p : Exponent) (ε : ℝ) (P Q : Points E S D) : Prop :=
  ∀ e s v, ((e,s),v) ∈ P → ∃ t u, ((e,t),u) ∈ Q ∧
    primal scalar ν r (s-t) ≤ η ∧ primal query μ p (v-u) ≤ ε

/-- Scalar approximation with exact expanded marginals can be applied
on either side of the projected vector approximation. -/
theorem compose (read : A → E × (D → ℝ) × ℝ) (b : ℝ)
    {P : Points E S D} {H Q : Set (A × (S → ℝ))}
    (hv : Approx query μ p ε P (project read b H))
    (hs : Approx scalar ν r η H Q) :
    JointCover scalar ν r η query μ p ε P (project read b Q) ∧
    JointCover scalar ν r η query μ p ε (project read b Q) P := by
  constructor
  · intro e s v h
    obtain ⟨u, ⟨a, ha, hb, he, hu⟩, hε⟩ := hv.1 (e,s) v h
    obtain ⟨t, ht, hη⟩ := hs.1 a s ha
    exact ⟨t, u, ⟨a, ht, hb, he, hu⟩, hη, hε⟩
  · rintro e s v ⟨a, ha, hb, he, hu⟩
    obtain ⟨t, ht, hη⟩ := hs.2 a s ha
    obtain ⟨u, hp, hε⟩ := hv.2 (e,t) v ⟨a, ht, hb, he, hu⟩
    exact ⟨t, u, hp, hη, hε⟩


/-- Corollary 16, finite vector exponent. The scalar hull is over expanded
paths. Its approximation must preserve *all* expanded arc marginals.
The conclusion compares the joint projection directly to the original hull. -/
theorem joint_of_witnesses [Fintype X] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup A] [Module ℝ A]
    (e : Y → E) (s : Y → S → ℝ) (score : Y → D → ℝ) (forget : X → Y)
    (u : X → D → ℝ) (marg : X → A) (read : A →ₗ[ℝ] E × (D → ℝ) × ℝ)
    (bad : X → I → ℕ) (b τ : ℝ) {P : ℕ} (hP : 0 < P) (hp : Anchor.AtMost P p)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hb : τ ^ P + b ≤ ε ^ P)
    (localOutput : ∀ x, read (marg x) = (e (forget x), u x, charge μ bad x))
    (h : ReadBound query bad τ (score ∘ forget) u)
    (witness : ∀ y, ∃ x, forget x = y ∧ charge μ bad x ≤ b)
    {Q : Set (A × (S → ℝ))}
    (hs : Approx scalar ν r η
      (convexHull ℝ (Set.range fun x => (marg x, s (forget x)))) Q) :
    let H := convexHull ℝ (Set.range fun y => ((e y, s y), score y))
    JointCover scalar ν r η query μ p ε H (project read b Q) ∧
    JointCover scalar ν r η query μ p ε (project read b Q) H := by
  apply compose read b _ hs
  rw [project_hull (fun x => e (forget x)) (fun x => s (forget x)) u marg read bad μ b localOutput]
  exact approximation (fun y => (e y, s y)) score forget h hτ hμ h1 hP hp hε hb witness


/-- If all retained paths pass their tests, use the same readout with
budget zero. This also covers the maximum norm. -/
theorem joint_uniform [Fintype X] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup A] [Module ℝ A]
    (e : Y → E) (s : Y → S → ℝ) (score : Y → D → ℝ) (forget : X → Y)
    (u : X → D → ℝ) (marg : X → A) (read : A →ₗ[ℝ] E × (D → ℝ) × ℝ)
    (bad : X → I → ℕ) (p : Exponent) (hμ : ∀ i, 0 < μ i) (h1 : ∑ i, μ i = 1)
    (hε : 0 ≤ ε)
    (localOutput : ∀ x, read (marg x) = (e (forget x), u x, 0))
    (h : ReadBound query bad ε (score ∘ forget) u)
    (passes : ∀ x i, bad x i = 0) (witness : Function.Surjective forget)
    {Q : Set (A × (S → ℝ))}
    (hs : Approx scalar ν r η
      (convexHull ℝ (Set.range fun x => (marg x, s (forget x)))) Q) :
    let H := convexHull ℝ (Set.range fun y => ((e y, s y), score y))
    JointCover scalar ν r η query μ p ε H (project read 0 Q) ∧
    JointCover scalar ν r η query μ p ε (project read 0 Q) H := by
  have hc x : charge μ bad x = 0 := by simp [charge, passes]
  have hl x : read (marg x) = (e (forget x), u x, charge μ bad x) := by
    rw [hc, localOutput]
  have same (F : X → (E × (S → ℝ)) × (D → ℝ)) :
      (budgetLift μ bad 0).proj F = (simplex X).proj F := by
    ext z
    constructor
    · rintro ⟨π,hπ,hm⟩
      exact ⟨π, ⟨hπ.nonneg, hπ.total, fun t => t.elim⟩, hm⟩
    · rintro ⟨π,hπ,hm⟩
      exact ⟨π, ⟨hπ.nonneg, hπ.total, fun t => by simp [budgetLift, hc]⟩, hm⟩
  apply compose read 0 _ hs
  rw [project_hull (fun x => e (forget x)) (fun x => s (forget x)) u marg read bad μ 0 hl, same]
  exact approximation_uniform (fun y => (e y, s y)) score forget h passes hε hμ h1 p witness


omit [Nonempty I] in
/-- The expanded graph may already use an approximate scalar solver.
Its loss is added exactly once to the vector loss. -/
theorem signed_path (cost : Y → ℝ) (s : Y → S → ℝ) (score : Y → D → ℝ)
    (forget : X → Y) (w : D → ℝ) (ws : S → ℝ) {τ : ℝ} {bad : X → I → ℕ}
    {u : X → D → ℝ} (h : ReadBound query bad τ (score ∘ forget) u)
    (hτ : 0 ≤ τ) (hs : τ ≤ ε / 4)
    (witness : ∀ y, ∃ x, forget x = y ∧
      charge (alpha query w) bad x ≤ ε / 4 * mass w)
    (x : X) (best : ∀ z,
      value w (value ws (cost (forget z)) (s (forget z))) (u z) -
        charge (alpha query w) bad z - η * mass ws ≤
      value w (value ws (cost (forget x)) (s (forget x))) (u x) -
        charge (alpha query w) bad x)
    (y : Y) :
    value w (value ws (cost y) (s y)) (score y) - (η * mass ws + ε * mass w) ≤
      value w (value ws (cost (forget x)) (s (forget x))) (score (forget x)) := by
  obtain ⟨z, rfl, hz⟩ := witness y
  have hx := abs_le.mp (h.value_error hτ x w (value ws (cost (forget x)) (s (forget x))))
  have hy := abs_le.mp (h.value_error hτ z w (value ws (cost (forget z)) (s (forget z))))
  simp only [Function.comp_apply] at hx hy
  linarith only [hx.1, hy.2, hz, best z, mul_le_mul_of_nonneg_right hs (mass_nonneg w)]

end
end IntervalSums.CutCompose
