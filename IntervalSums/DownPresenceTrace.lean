/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DownPresenceEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Identical inherited traces in different child contexts

When two restrictions of the same upstream transcript succeed for
the same scope, they produce the same trace, even across a change of
header alphabet. Together with slot presence this retains the entire
positive-depth descending part of the child monitor.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical GridFit ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P e : ℕ} {Ω Y Y₁ Y₂ : Type}

namespace Point

private theorem convert_some {A B : Type} {x : A} {y : B} (h : convert x = some y) :
    HEq x y := by
  unfold convert at h
  split at h
  · rename_i he
    cases h
    exact he.choose_spec
  contradiction

theorem read_heq {k k₁ k₂ : Fin (Full.cap m)} {A : Origin P Ω k}
    {B : Origin P Ω k₁} {C : Origin P Ω k₂}
    {hk : k = k₁} {hk' : k = k₂} {s : Origin.Scope k}
    {t : Origin.Scope k₁} {t' : Origin.Scope k₂}
    {ht : smaller hk s t} {ht' : smaller hk' s t'}
    {z : A.Trace s} {x : B.Trace t} {y : C.Trace t'}
    (he : HEq t t') (hx : read A B hk s t ht z = some x)
    (hy : read A C hk' s t' ht' z = some y) : HEq x y := by
  subst k₁ k₂
  have he' := eq_of_heq he
  subst t'
  change (A.narrow s t ht z).bind convert = some x at hx
  change (A.narrow s t ht z).bind convert = some y at hy
  cases h : A.narrow s t ht z with
  | none => rw [h] at hx; contradiction
  | some a =>
    rw [h,Option.bind_some] at hx hy
    exact (convert_some hx).symm.trans (convert_some hy)

end Point

namespace Watch

theorem readAt_heq {D : Watch m e P Ω Y} {D₁ : Watch m e P Ω Y₁} {D₂ : Watch m e P Ω Y₂}
    {s : Fin e × Route m} {i : Y₁} {j : Y₂} {z : D.Transcript}
    {x : (D₁.data i).Trace (D₁.scope i)} {y : (D₂.data j).Trace (D₂.scope j)}
    (he : HEq (D₁.scope i) (D₂.scope j))
    (hx : D.readAt D₁ s i z = some x) (hy : D.readAt D₂ s j z = some y) : HEq x y := by
  unfold readAt at hx hy
  split at hx
  · rename_i hs
    rw [dif_pos hs] at hy
    dsimp only at hx hy
    split at hx <;> try contradiction
    split at hy <;> try contradiction
    split at hx <;> try contradiction
    split at hy <;> try contradiction
    exact Point.read_heq he hx hy
  contradiction

end Watch
end
end IntervalSums.Upper.NamedKey.PatternRoles

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (α : I → ℝ)
    (v v' t : Choice P V k) (w w' a : Key n m M)
    (ω ω' : AcceptedWord P × Fin (2^V.H))
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (z' : (watch P V hε hε' μ hμ weighted hn α v' w').Transcript)
    (b : (watch P V hε hε' μ hμ weighted hn α t a).Transcript)

theorem same_scope (hs : src t = src v) (s : Fin 16 × Route m)
    (he : Placement.enabled w.1 s) (hf : Placement.enabled a.1 s) :
    HEq ((watch P V hε hε' μ hμ weighted hn α v w).scope ⟨s,he⟩)
      ((watch P V hε hε' μ hμ weighted hn α t a).scope ⟨s,hf⟩) := by
  change HEq (Placement.scopeAt id (src v).1.level.val
    ((src v).2.getD (Turns.memory k 0)) _ _ he.1) (Placement.scopeAt id (src t).1.level.val
    ((src t).2.getD (Turns.memory k 0)) _ _ hf.1)
  rw [hs]

variable (hz : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v w z).mass ω ≠ 0)
    (hz' : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v' w' z').mass ω ≠ 0)
    (hb : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') t a b).mass ω' ≠ 0)
    (hb' : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v' w' z').mass ω' ≠ 0)

include hz hz' hb hb' in
theorem down_contexts (hs : src t = src v) (label : (src v).2 ≠ none)
    (child : (kids v').Has (src v)) (seed : w.2 = w'.2) (seed' : a.2 = w'.2) :
    Cuts.DownAgree (placement P V hε hε' v μ hμ weighted hn m) w
      (placement P V hε hε' t μ hμ weighted hn m) a ∧
    ∀ s, Cuts.inherited s → ∀ (he : Placement.enabled w.1 s) (hf : Placement.enabled a.1 s),
      HEq (z ⟨s,he⟩) (b ⟨s,hf⟩) := by
  constructor
  · obtain ⟨⟨hc,hw⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α v w raw z ω).mp hz
    obtain ⟨⟨hp,hw'⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α v' w' raw z' ω).mp hz'
    obtain ⟨⟨ht,ha⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α t a raw b ω').mp hb
    obtain ⟨⟨hp',ha'⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α v' w' raw z' ω').mp hb'
    exact down_agree P V hε hε' μ hμ weighted hn v v' t w w' a ω ω' hs label child
      hc hp ht hp' hw ha hw' ha'
  · intro s h he hf
    have hu := down_edge P V hε hε' μ hμ weighted hn α v v' w w' ω raw z z'
      hz hz' child seed ⟨s,he⟩ h
    have ht := down_edge P V hε hε' μ hμ weighted hn α t v' a w' ω' raw b z'
      hb hb' (by rw [hs]; exact child) seed' ⟨s,hf⟩ h
    exact Watch.readAt_heq (same_scope P V hε hε' μ hμ weighted hn α v t w a hs s he hf) hu ht

end
end IntervalSums.TurnRead.Physical
