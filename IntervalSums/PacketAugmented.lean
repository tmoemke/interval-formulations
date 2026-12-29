/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketEstimateNormalize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed rounding with supplemental records

The extra tests may be arbitrary nonnegative functions of the
truthful word. Their columns do not alter any grammar or sampling
law. In particular only the original records are needed to define
the canonical sampler and check its numerical error.
-/
namespace IntervalSums.Upper.NamedKey.Program
open Classical Finset Flow Signed Mixed
noncomputable section

set_option synthInstance.maxSize 4096

variable {n m P r e H : ℕ} {S A I D J E : Type} [Fintype A] [Fintype D]
    (X : Instance n A S I D)
    (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ)
    (Y : AcceptedWord X → D → ℝ)
    (F : AcceptedWord X → E → ℝ)


abbrev AugmentedColumn (E : Type) := Column X B ⊕ E

def augmentedRecords (ω : AcceptedWord X) : AugmentedColumn X B E → ℝ :=
  Sum.elim (records X B a h ω) (F ω)

omit [Fintype A] [Fintype D] in
theorem augmented_nonneg (hF : ∀ ω c, 0 ≤ F ω c) (ω : AcceptedWord X)
    (c : AugmentedColumn X B E) : 0 ≤ augmentedRecords X B a h F ω c := by
  cases c with
  | inl c => exact nonneg X B a h ω c
  | inr c => exact hF ω c

omit [Fintype D] in
theorem augmented_positive (s : AcceptedWord X → ℝ) :
    Positive s (augmentedRecords X B a h F) ↔
      Positive s (records X B a h) ∧ Positive s F := by
  constructor
  · intro hp
    exact ⟨fun c => hp (.inl c),fun c => hp (.inr c)⟩
  rintro ⟨hp,hq⟩ (c|c)
  · exact hp c
  exact hq c

section Dimensions
variable [Fintype J] [Fintype E]

omit [Fintype A] in
theorem augmented_inequalities :
    Fintype.card (AugmentedColumn X B E) = Fintype.card (Column X B) + Fintype.card E :=
  Fintype.card_sum

theorem augmented_equations :
    Fintype.card (Fields (AugmentedColumn X B E) (axes n A D)) =
      Fintype.card (Column X B) + Fintype.card E + (n * Fintype.card A + Fintype.card D) + 1 := by
  rw [Signed.fields,augmented_inequalities]
  simp only [Signed.axes,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem augmented_linear :
    ∃ row : Fields (AugmentedColumn X B E) (axes n A D) →
        Fields (AugmentedColumn X B E) (axes n A D) → ℝ,
      ∀ e v, (e,v) ∈ region X (augmentedRecords X B a h F) Y ↔
        ∃ w : AugmentedColumn X B E → ℝ, (∀ c, 0 ≤ w c) ∧
          ∀ i, ∑ j, pack 1 w (Sum.elim e v) j * row i j = 0 :=
  lp X (augmentedRecords X B a h F) Y

end Dimensions

attribute [local instance] Plan.states Plan.tuples Plan.eqS Plan.eqT

namespace Plan
variable (L : Plan X B)

omit [Fintype D] in
theorem augmented_sample : Sample (augmentedRecords X B a h F) (L.jointLaw X B) L.G := by
  have hc := L.sample X B a h
  exact ⟨hc.normal,hc.support,fun t s hp =>
    hc.counts t s ((augmented_positive X B a h F s).mp hp).1⟩

def AugmentedEstimate (w : D → ℝ) (u v : ℝ) : Prop :=
  (∀ s : AcceptedWord X → ℝ, (∑ ω, s ω) = 1 → Positive s (records X B a h) →
    Positive s F → 0 ≤ eval s (fun ω =>
      (L.jointLaw X B ω).avg (Flow.Tree.total L.score) + u - ∑ d, w d * Y ω d)) ∧
  ∀ (s : AcceptedWord X → ℝ) (ht : ∑ ω, s ω = 1) (hp : Positive s (records X B a h)),
    let K := (sampler X _ (L.sample X B a h) L.separated s ht hp).law
    K.avg (Flow.Tree.total L.score) ≤
      K.avg (fun x => ∑ d, w d * X.value (L.decode x) d) + v

theorem augment {w : D → ℝ} {u v : ℝ} (hl : L.Estimate X B a h Y w u v) :
    L.AugmentedEstimate X B a h Y F w u v :=
  ⟨fun s _ hp _ => hl.1 s hp,hl.2⟩

end Plan

variable [Fintype I] [Nonempty I] {μ : I → ℝ} (p : Exponent) {ε : ℝ}

theorem augmented_rounds (hF : ∀ ω c, 0 ≤ F ω c)
    (hl : ∀ w : D → ℝ, ∃ (L : Plan X B) (u v : ℝ), L.AugmentedEstimate X B a h Y F w u v ∧
      u+v ≤ ε * dual (fun d => (X.addr d).index) μ p w) :
    Rounds X (augmentedRecords X B a h F) Y p μ ε := by
  intro s ht hp w
  obtain ⟨L,u,v,⟨hf,hg⟩,hb⟩ := hl w
  have ha := L.augmented_sample X B a h F
  have ho : Observable (augmentedRecords X B a h F) (fun ω =>
      (L.jointLaw X B ω).avg (Flow.Tree.total L.score) + u - ∑ d, w d * Y ω d) := by
    refine ha.observable_normalized L.separated (augmented_nonneg X B a h F hF) _ ?_
    intro t ht' hp'
    obtain ⟨h₀,h₁⟩ := (augmented_positive X B a h F t).mp hp'
    exact hf t ht' h₀ h₁
  obtain ⟨y,hx,hy⟩ := round_of_sample X _ ha L.separated s ht hp w
    L.emit L.decode L.accepted L.letter (L.emission X B) L.score u v ho
    (hg s ht ((augmented_positive X B a h F s).mp hp).1)
  exact ⟨y,hx,hy.trans (add_le_add_right hb _)⟩

end
end IntervalSums.Upper.NamedKey.Program
