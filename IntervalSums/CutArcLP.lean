/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutGraph
public import IntervalSums.CutLayerFlow
public import IntervalSums.CutParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 11 with one variable per expanded transition

A graph includes the dummy step entering cut zero. The finite-exponent
branch has one additional inequality on the mean price. In the uniform
branch all forbidden transitions have already been removed.
-/

namespace IntervalSums.CutGraph
open CutPaths CutLocal CutVector Layered Lift Mixed
noncomputable section

variable {V G X Y C I D A E : Type} {n h l B : ℕ} [Fintype G] [DecidableEq V]
    [AddCommGroup E] [Module ℝ E]

/-- The nonnegativity rows are indexed by (layer,edge). The remaining
constraints of UnitFlow are equations. -/
def project (F : Layered V G n) (R : Marginal G n →ₗ[ℝ] E × (D → ℝ) × ℝ)
    (b : ℝ) : Set (E × (D → ℝ)) :=
  {y | ∃ z, F.UnitFlow z ∧ (R z).2.2 ≤ b ∧ ((R z).1, (R z).2.1) = y}

theorem projection [Fintype X] [Fintype I] (F : Layered V G n)
    (path : X → Fin (n+1) → G) (legal : ∀ p, F.Legal p ↔ ∃ x, path x = p)
    (R : Marginal G n →ₗ[ℝ] E × (D → ℝ) × ℝ)
    (e : X → E) (u : X → D → ℝ) (bad : X → I → ℕ) (μ : I → ℝ) (b : ℝ)
    (out : ∀ x, R (incidence (path x)) = (e x, u x, charge μ bad x)) :
    project F R b = (budgetLift μ bad b).proj (fun x => (e x,u x)) := by
  let m := fun x => incidence (path x)
  have he : ∀ z, F.UnitFlow z ↔ z ∈ (simplex X).proj m := by
    intro z
    unfold m
    rw [simplex_proj, ← unitFlow_eq path legal]
    rfl
  have hm (π : X → ℝ) :
      R (mean π m) = (mean π e, mean π u, ∑ x, π x * charge μ bad x) := by
    simp only [mean, m, map_sum, map_smul, out, Prod.smul_mk, smul_eq_mul]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hs (π : X → ℝ) :
      mean π (fun x => (e x, u x)) = (mean π e, mean π u) := by
    apply Prod.ext <;> simp only [mean, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk]
  ext y
  constructor
  · rintro ⟨z,hz,hb,rfl⟩
    obtain ⟨π,hπ,rfl⟩ := (he z).mp hz
    rw [hm] at hb ⊢
    exact ⟨π,⟨hπ.nonneg,hπ.total,fun _ => hb⟩,hs π⟩
  · rintro ⟨π,hπ,rfl⟩
    refine ⟨mean π m,(he _).mpr ⟨π,⟨hπ.nonneg,hπ.total,fun t => t.elim⟩,rfl⟩,?_⟩
    rw [hm,hs]
    exact ⟨hπ.bound (),rfl⟩

/-- With the zero-failure graph no extra inequality is needed. -/
def free (F : Layered V G n) (R : Marginal G n →ₗ[ℝ] E × (D → ℝ) × ℝ) :
    Set (E × (D → ℝ)) :=
  {y | ∃ z, F.UnitFlow z ∧ ((R z).1, (R z).2.1) = y}

theorem projection_free [Fintype X] (F : Layered V G n)
    (path : X → Fin (n+1) → G) (legal : ∀ p, F.Legal p ↔ ∃ x, path x = p)
    (R : Marginal G n →ₗ[ℝ] E × (D → ℝ) × ℝ)
    (e : X → E) (u : X → D → ℝ) (c : X → ℝ)
    (out : ∀ x, R (incidence (path x)) = (e x, u x, c x)) :
    free F R = (simplex X).proj (fun x => (e x, u x)) := by
  let m := fun x => incidence (path x)
  have he : ∀ z, F.UnitFlow z ↔ z ∈ (simplex X).proj m := by
    intro z
    unfold m
    rw [simplex_proj, ← unitFlow_eq path legal]
    rfl
  have hm (π : X → ℝ) :
      ((R (mean π m)).1,(R (mean π m)).2.1) = mean π (fun x => (e x,u x)) := by
    simp only [mean, m, map_sum, map_smul, out, Prod.smul_mk]
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨π,hπ,rfl⟩ := (he z).mp hz
    exact ⟨π,hπ,(hm π).symm⟩
  · rintro ⟨π,hπ,rfl⟩
    exact ⟨mean π m,(he _).mpr ⟨π,hπ,rfl⟩,hm π⟩

namespace Base
variable {M : CutFormulation.Instance Y C I D A n h l} (P : Base M V G)
  [Fintype C] [DecidableEq C] [Fintype I] [Fintype Y]

omit [DecidableEq V] [Fintype I] [Fintype Y] [Fintype G] [DecidableEq C] in
theorem incidence_marg (x : Expanded Y C n B) :
    incidence (transition M P.arc x) = marg M P.arc x := by
  classical
  funext j e
  unfold incidence marg
  split_ifs <;> rfl

theorem finite_eq (B : ℕ) (T : Tables C I) (μ : I → ℝ) (b : ℝ)
    (label : D → G → A) (ha : ReadsArc M P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y) :
    CutGraph.project (P.expand B) (readout M T μ label orig) b =
      (budgetLift μ (M.bad (B := B) T) b).proj (fun x => (e x.1,M.output T x)) :=
  projection _ _ (P.legal_iff B) _ _ _ _ _ _
    (fun x => by rw [P.incidence_marg]; exact readout_eq M T μ P.arc label ha e orig he x)

theorem uniform_eq (B : ℕ) (T : Tables C I)
    (label : D → G → A) (ha : ReadsArc M P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y) :
    free (P.passing B T) (readout M T 0 label orig) =
      (simplex (M.Passing B T)).proj (fun x => (e x.val.1,M.output T x.val)) :=
  projection_free _ _ (P.passing_iff B T) _ _ _ (fun x => charge 0 (M.bad T) x.val)
    (fun x => by rw [P.incidence_marg]; exact readout_eq M T 0 P.arc label ha e orig he x.val)

end Base

open CutParameters

/-- An explicit count of the nonnegativity inequalities. The averaged LP
uses in addition one mean price bound. -/
theorem rows (G C : Type) [Fintype G] [Fintype C] [DecidableEq C] (n u B : ℕ) :
    Fintype.card (Fin (n+1) × Edge G C u B) ≤
      (n+1) * (Fintype.card G * (2^(Fintype.card C * (height u + B)))^2) := by
  rw [card_variables]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (state_count _ _ _) _))

variable [Fintype C] [DecidableEq C] [Fintype I] [Fintype Y] [Fintype D]
    [Nonempty I] {ε : ℝ} (X : CutParameters.Data Y C I D A n)

/-- The uniform graph is chosen once. It works for all query weights and
all norms, in particular the maximum norm. -/
theorem compact_uniform (P : Base (X.build ε) V G)
    (label : D → G → A) (ha : ReadsArc (X.build ε) P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    let M := X.build ε
    let H := height (X.g n)
    ∃ B : ℕ, (B : ℝ) ≤ (32/ε) * (H + 1 : ℝ) * H ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
       ∀ μ : I → ℝ, (∀ i, 0 < μ i) → (∑ i, μ i) = 1 → ∀ p : Exponent,
         Approx X.query μ p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
           (free (P.passing B T) (readout M T 0 label orig)) := by
  obtain ⟨B,hB,T,ht,h⟩ := X.uniform e hε h1
  refine ⟨B,hB,T,ht,fun μ hμ hs p => ?_⟩
  rw [P.uniform_eq B T label ha e orig he]
  exact h μ hμ hs p

/-- For finite p choose the smaller of the two bit bounds. The projected
formulation has only arc variables in either case. -/
theorem compact [Nonempty C] (P : Base (X.build ε) V G)
    (label : D → G → A) (ha : ReadsArc (X.build ε) P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    {μ : I → ℝ} (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    {q : ℕ} (hq : 0 < q) {p : Exponent} (hp : Anchor.AtMost q p)
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    let M := X.build ε
    let H := height (X.g n)
    let r := rankBound (Fintype.card I) (Fintype.card C) H (resolution ε) q
    ∃ B : ℕ, (B : ℝ) ≤ (32/ε) * (min r ((H+1)*H) : ℕ) ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
        Approx X.query μ p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
          (if r ≤ (H+1)*H then
            project (P.expand B) (readout M T μ label orig) ((ε/4)^q)
          else free (P.passing B T) (readout M T 0 label orig)) := by
  obtain ⟨B,hB,T,ht,h⟩ := X.best e hμ hs hq hp hε h1
  refine ⟨B,hB,T,ht,?_⟩
  simp only [P.finite_eq B T μ _ label ha e orig he, P.uniform_eq B T label ha e orig he]
  exact h

end
end IntervalSums.CutGraph
