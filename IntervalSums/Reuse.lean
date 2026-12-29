/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Duality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reusing the formulation

Both directions of approximate inclusion preserve the letter variables.
The side conditions and letter terms here are arbitrary, so the results in
particular apply to polyhedral side conditions and affine terms. The finite
value theorem only assumes that one side is feasible and bounded above.
-/
namespace IntervalSums.Mixed
open Finset
noncomputable section

variable {I D E Y R : Type} [Fintype I] [Nonempty I] [Fintype D]
    {query : D → I} {μ : I → ℝ} {p : Exponent} {ε : ℝ} {P Q : Set (E × (D → ℝ))}

def objective (c : E → ℝ) (w : D → ℝ) (u : E × (D → ℝ)) :=
  c u.1 + ∑ d, w d * u.2 d

theorem objective_error (hμ : ∀ i, 0 < μ i) (c : E → ℝ) (w : D → ℝ)
    (e : E) {v u : D → ℝ} (h : primal query μ p (v-u) ≤ ε) :
    |objective c w (e,v) - objective c w (e,u)| ≤ ε * dual query μ p w := by
  simpa only [objective, add_sub_add_left_eq_sub, Pi.sub_apply, mul_sub, sum_sub_distrib] using
    dot_le_of_primal_le query hμ p w h

/-- The matching point of the second formulation works for all objectives at once. -/
theorem Covers.match_objectives (h : Covers query μ p ε P Q) (hμ : ∀ i, 0 < μ i)
    {e : E} {v : D → ℝ} (hv : (e,v) ∈ P) :
    ∃ u, (e,u) ∈ Q ∧ ∀ c w,
      |objective c w (e,v) - objective c w (e,u)| ≤ ε * dual query μ p w := by
  obtain ⟨u, hu, he⟩ := h e v hv
  exact ⟨u, hu, fun c w => objective_error hμ c w e he⟩

theorem Covers.objective_le (h : Covers query μ p ε P Q) (hμ : ∀ i, 0 < μ i)
    (c : E → ℝ) (w : D → ℝ) {a b : ℝ}
    (ha : IsLUB (objective c w '' P) a) (hb : IsLUB (objective c w '' Q) b) :
    a ≤ b + ε * dual query μ p w := by
  apply ha.2
  rintro _ ⟨⟨e, v⟩, hv, rfl⟩
  obtain ⟨u, hu, he⟩ := h.match_objectives hμ hv
  have H := (abs_le.mp (he c w)).2
  exact (sub_le_iff_le_add'.mp H).trans (add_le_add_left (hb.1 ⟨(e,u), hu, rfl⟩) _)

theorem Approx.objective_error (h : Approx query μ p ε P Q) (hμ : ∀ i, 0 < μ i)
    (c : E → ℝ) (w : D → ℝ) {a b : ℝ}
    (ha : IsLUB (objective c w '' P) a) (hb : IsLUB (objective c w '' Q) b) :
    |a - b| ≤ ε * dual query μ p w := by
  have H₁ := h.1.objective_le hμ c w ha hb
  have H₂ := h.2.objective_le hμ c w hb ha
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Several
variable [Fintype R] [Nonempty R]
    (H : E → Y → Prop) (a : R → E → Y → ℝ) (w : R → D → ℝ)

/-- The hypograph constraints of the simultaneous optimization problem. -/
def feasibleAt (P : Set (E × (D → ℝ))) (e : E) (y : Y) (θ : ℝ) : Prop :=
  H e y ∧ ∃ v, (e,v) ∈ P ∧ ∀ r, θ ≤ a r e y + ∑ d, w r d * v d

def feasiblePairs (P : Set (E × (D → ℝ))) : Set (E × Y) :=
  {u | ∃ θ, feasibleAt H a w P u.1 u.2 θ}

def levels (P : Set (E × (D → ℝ))) : Set ℝ :=
  {θ | ∃ e y, feasibleAt H a w P e y θ}

def cost (query : D → I) (μ : I → ℝ) (p : Exponent) (ε : ℝ) (w : R → D → ℝ) :=
  ε * maxOf (fun r => dual query μ p (w r))

theorem Covers.shift (h : Covers query μ p ε P Q) (hμ : ∀ i, 0 < μ i) (hε : 0 ≤ ε)
    {e : E} {y : Y} {θ : ℝ} (ht : feasibleAt H a w P e y θ) :
    feasibleAt H a w Q e y (θ - cost query μ p ε w) := by
  obtain ⟨hH,v,hv,hθ⟩ := ht
  obtain ⟨u,hu,huv⟩ := h.match_objectives hμ hv
  refine ⟨hH,u,hu,fun r => ?_⟩
  have he := (abs_le.mp (huv (fun e => a r e y) (w r))).2.trans
    (mul_le_mul_of_nonneg_left (at_le_max (fun r => dual query μ p (w r)) r) hε)
  simp only [objective] at he
  unfold cost
  linarith [hθ r]

theorem Approx.symm (h : Approx query μ p ε P Q) : Approx query μ p ε Q P :=
  ⟨h.2, h.1⟩

theorem Approx.feasiblePairs_eq (h : Approx query μ p ε P Q)
    (hμ : ∀ i, 0 < μ i) (hε : 0 ≤ ε) :
    feasiblePairs H a w P = feasiblePairs H a w Q := by
  ext u
  constructor
  · rintro ⟨θ,hθ⟩
    exact ⟨_,h.1.shift H a w hμ hε hθ⟩
  · rintro ⟨θ,hθ⟩
    exact ⟨_,h.2.shift H a w hμ hε hθ⟩

theorem Covers.level_shift (h : Covers query μ p ε P Q) (hμ : ∀ i, 0 < μ i) (hε : 0 ≤ ε)
    {θ : ℝ} (ht : θ ∈ levels H a w P) : θ - cost query μ p ε w ∈ levels H a w Q := by
  obtain ⟨e,y,hθ⟩ := ht
  exact ⟨e,y,h.shift H a w hμ hε hθ⟩

theorem Covers.value_le (h : Covers query μ p ε P Q) (hμ : ∀ i, 0 < μ i) (hε : 0 ≤ ε)
    {s t : ℝ} (hs : IsLUB (levels H a w P) s) (ht : IsLUB (levels H a w Q) t) :
    s ≤ t + cost query μ p ε w :=
  hs.2 fun _ hθ => sub_le_iff_le_add.mp (ht.1 (h.level_shift H a w hμ hε hθ))

theorem Approx.value_error (h : Approx query μ p ε P Q) (hμ : ∀ i, 0 < μ i) (hε : 0 ≤ ε)
    {s t : ℝ} (hs : IsLUB (levels H a w P) s) (ht : IsLUB (levels H a w Q) t) :
    |s - t| ≤ cost query μ p ε w := by
  have H₁ := h.1.value_le H a w hμ hε hs ht
  have H₂ := h.2.value_le H a w hμ hε ht hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Corollary 4. Feasibility and boundedness on the first side suffice.
The theorem also applies when the supremum is not attained. -/
theorem Approx.reuse (h : Approx query μ p ε P Q) (hμ : ∀ i, 0 < μ i) (hε : 0 ≤ ε)
    (hne : (levels H a w P).Nonempty) (hb : BddAbove (levels H a w P)) :
    feasiblePairs H a w P = feasiblePairs H a w Q ∧
    (levels H a w Q).Nonempty ∧ BddAbove (levels H a w Q) ∧
    |sSup (levels H a w P) - sSup (levels H a w Q)| ≤
      ε * maxOf (fun r => dual query μ p (w r)) := by
  have hne' : (levels H a w Q).Nonempty := by
    obtain ⟨θ,hθ⟩ := hne
    exact ⟨_,h.1.level_shift H a w hμ hε hθ⟩
  have hb' : BddAbove (levels H a w Q) := by
    obtain ⟨b,hb⟩ := hb
    exact ⟨b + cost query μ p ε w, fun _ hθ =>
      sub_le_iff_le_add.mp (hb (h.2.level_shift H a w hμ hε hθ))⟩
  exact ⟨h.feasiblePairs_eq H a w hμ hε, hne', hb',
    h.value_error H a w hμ hε (isLUB_csSup hne hb) (isLUB_csSup hne' hb')⟩

end Several
end
end IntervalSums.Mixed
