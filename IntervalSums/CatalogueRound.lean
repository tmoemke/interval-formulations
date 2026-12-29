/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueLP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rounding criterion for the catalogue LP

Use one LP for every objective. The enlarged grammar and all its list
experiments may depend on the objective. Their tree laws at truthful
words need only give the stated local count identities. The remaining
numerical obligations compare the reported score to the additive
terminal score and that score to the sampled word.
-/
namespace IntervalSums.Upper.NamedKey.Program
open Classical Finset Flow Signed Mixed
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e H : ℕ} {S A I D J : Type} [Fintype A] [Fintype D]
    (X : Instance n A S I D)
    (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ)
    (Y : AcceptedWord X → D → ℝ)

structure Plan where
  U : Type
  T : Type
  states : Fintype U
  tuples : Fintype T
  eqS : DecidableEq U
  eqT : DecidableEq T
  G : System U T
  separated : G.RootsSeparate
  law : AcceptedWord X × Fin (2^H) → Law (Flow.Tree T)
  normal : ∀ z, (law z).Normal
  support : ∀ z, (law z).Supports G.Accepted
  terms : T → B.Terms
  counts : ∀ t z, (law z).avg (fun x => x.count t) = (terms t).value z
  emit : (Fin n × A) → T → ℝ
  decode : Flow.Tree T → Word n A
  accepted : ∀ x, G.Accepted x → X.Accepted (decode x)
  letter : ∀ x, G.Accepted x → ∀ i, x.total (emit i) = letters (decode x) i
  exact : ∀ z i, (law z).avg (Flow.Tree.total (emit i)) = letters z.1.val i
  score : T → ℝ

attribute [local instance] Plan.states Plan.tuples Plan.eqS Plan.eqT

namespace Plan
variable (L : Plan X B)

def jointLaw (ω : AcceptedWord X) :=
  Law.mix (ShiftRows.weights H ω) (ShiftRows.nonneg H ω) (fun i => L.law (ω,i))

omit [Fintype D] in
theorem sample : Sample (records X B a h) (L.jointLaw X B) L.G := by
  have he := B.sample (ShiftRows.weights H) (ShiftRows.nonneg H)
    L.law (ShiftRows.normal H) L.normal L.support L.terms L.counts
  exact ⟨he.normal,he.support,fun t p hp =>
    he.counts t p (local_positive X B a h hp)⟩

omit [Fintype A] [Fintype D] in
theorem emission (ω : AcceptedWord X) (i : Fin n × A) :
    (L.jointLaw X B ω).avg (Flow.Tree.total (L.emit i)) = letters ω.val i := by
  simp only [jointLaw,Law.mix_avg,L.exact,← sum_mul,ShiftRows.normal,one_mul]

def Estimate (w : D → ℝ) (u v : ℝ) : Prop :=
  Observable (records X B a h) (fun ω =>
    (L.jointLaw X B ω).avg (Flow.Tree.total L.score) + u - ∑ d, w d * Y ω d) ∧
  ∀ (s : AcceptedWord X → ℝ) (ht : ∑ ω, s ω = 1) (hp : Positive s (records X B a h)),
    let K := (sampler X _ (L.sample X B a h) L.separated s ht hp).law
    K.avg (Flow.Tree.total L.score) ≤
      K.avg (fun x => ∑ d, w d * X.value (L.decode x) d) + v

end Plan

variable [Fintype I] [Nonempty I] {μ : I → ℝ} (p : Exponent) {ε : ℝ}

theorem approximation (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (he : 0 ≤ ε)
    (hy : ∀ ω, primal (fun d => (X.addr d).index) μ p (X.value ω.val - Y ω) ≤ ε)
    (hl : ∀ w : D → ℝ, ∃ (L : Plan X B) (u v : ℝ), L.Estimate X B a h Y w u v ∧
      u+v ≤ ε * dual (fun d => (X.addr d).index) μ p w) :
    Approx (fun d => (X.addr d).index) μ p ε (jointHull X) (region X (records X B a h) Y) := by
  refine Signed.approximation X _ _ p hμ hs he (nonneg X B a h) hy ?_
  intro s ht hp w
  obtain ⟨L,u,v,⟨hf,hg⟩,hb⟩ := hl w
  obtain ⟨y,hx,hy'⟩ := round_of_sample X _ (L.sample X B a h) L.separated s ht hp w
    L.emit L.decode L.accepted L.letter (L.emission X B) L.score u v hf (hg s ht hp)
  exact ⟨y,hx,hy'.trans (add_le_add_right hb _)⟩

end
end IntervalSums.Upper.NamedKey.Program
