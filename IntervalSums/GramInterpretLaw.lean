/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedRounding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Decoding an objective-dependent tree law

The signed weights may be indexed by arbitrary derivations. The
first estimate compares the reported scores with a proxy on those
derivations. The second compares that proxy with the value of an
accepted word drawn from a nonnegative law.
-/
namespace IntervalSums.Signed.Gram
open Finset Flow Flow.System

noncomputable section

variable {n : ℕ} {S A I Z C Ω U T : Type} [Fintype Ω] [Fintype Z]
    (P : Instance n A S I Z) (s : Ω → ℝ) (e : Ω → Fin n × A → ℝ)
    (w : Z → ℝ) (f : Ω → ℝ) (b : ℝ)

/-- The exact marginal identity and one comparison under one law. -/
def Decoding : Prop :=
  ∃ K : Law (Word n A), K.Normal ∧ K.Supports P.Accepted ∧
    (∀ i, (K.avg fun x => letters x i) = table s e i) ∧
    eval s f ≤ (K.avg fun x => ∑ z, w z * P.value x z) + b

theorem Decoding.combine (h : Decoding P s e w f b) (y : Ω → Z → ℝ)
    (h₁ : ∑ z, w z * table s y z ≤ eval s f + b) :
    ∃ u : Z → ℝ, (table s e,u) ∈ jointHull P ∧
      ∑ z, w z * table s y z ≤ (∑ z, w z * u z) + (b+b) := by
  obtain ⟨K,hn,hs,hm,h₂⟩ := h
  have hh := hull_of_law P K hn hs
  rw [funext hm] at hh
  rw [K.avg_weighted_sum univ w (fun z x => P.value x z)] at h₂
  exact ⟨_,hh,h₁.trans ((add_le_add_left h₂ b).trans_eq (add_assoc _ _ _))⟩

variable [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    {H : System U T} {M : Ω → C → ℝ} (L : Ω → Law (Flow.Tree T))
    (h : Sample M L H) (hr : H.RootsSeparate) (ht : ∑ ω, s ω = 1) (hp : Positive s M)

/-- A packet sampler suffices. Its tuple counts are read using only
the main columns. The score need only be additive on packet trees. -/
theorem Decoding.ofSample (emit : (Fin n × A) → T → ℝ)
    (decode : Flow.Tree T → Word n A)
    (hd : ∀ x, H.Accepted x → P.Accepted (decode x))
    (hm : ∀ x, H.Accepted x → ∀ i, x.total (emit i) = letters (decode x) i)
    (he : ∀ ω i, (L ω).avg (Flow.Tree.total (emit i)) = e ω i)
    (score : T → ℝ) (hf : ∀ ω, (L ω).avg (Flow.Tree.total score) = f ω)
    (second : let K := (signed_feasible_of_separate s L hr ht h.normal h.support (h.nonneg hp)).law
              K.avg (Flow.Tree.total score) ≤ K.avg (fun x => ∑ z, w z * P.value (decode x) z) + b) :
    Decoding P s e w f b := by
  let k := signed_feasible_of_separate s L hr ht h.normal h.support (h.nonneg hp)
  let K := k.law
  have eq (g : T → ℝ) :
      K.avg (Flow.Tree.total g) = eval s (fun ω => (L ω).avg (Flow.Tree.total g)) :=
    (k.avg_total g).trans (signed_total s L g)
  refine ⟨K.map decode,by simpa [Law.Normal] using k.normal,
    fun j hj => hd _ (k.supports j hj),?_,?_⟩
  · intro i
    change K.avg (fun x => letters (decode x) i) = _
    rw [K.avg_congr (g := Flow.Tree.total (emit i))
      (fun j hj => (hm _ (k.supports j hj) i).symm),eq]
    simp only [he,table]
  rw [← funext hf,← eq score]
  exact second

end
end IntervalSums.Signed.Gram
