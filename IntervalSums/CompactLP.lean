/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Coordinates
public import IntervalSums.ProtocolObserve
public import IntervalSums.DecoratedObserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A compact LP for fixed address weights

Read each score and the penalty on the very same expansion. Imposing
one extra inequality on the transition masses gives the two inclusions
with exact letter marginals and a weighted sum of absolute errors.
-/
namespace IntervalSums.Compact
open Coordinates Columns Optimization Classical
noncomputable section

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

variable {n : ℕ} {A S I D : Type} [Fintype I] [Fintype D]
    (P : Instance n A S I D) {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))
    (w : D → ℝ)

def outputs : (Fin n × A) ⊕ D ⊕ Unit → Tuple P U w → ℝ
  | .inl j => fun t => Ordinary.indicator j (Decorated.base t)
  | .inr (.inl d) => Decorated.observe (Coordinates.score P (Scale.levels P U) w (exponent ε) d)
  | .inr (.inr _) => Decorated.observe (cost P (Scale.levels P U) w (exponent ε))

abbrev features := Flow.coeff (oneRow P U (exponent ε) w) (marginal P U)
  (rounded P U (exponent ε) w)

theorem agrees {z : Flow.Tree (Tuple P U w)} (hz : (grammar P U w).Accepted z)
    {x : Word n A} (hx : P.Accepted x)
    (hp : Scale.permitted P U x (Ordinary.erase (Decorated.forget z)))
    (hf : ∀ f, (Decorated.forget z).total (Ordinary.emit f) = ∑ i, f i (x i)) :
    Flow.agrees (outputs P U w) (features P U w) z
      ⟨(x,Scale.decoded hp),hx,_,hp,rfl⟩ := by
  let L := Scale.levels P U
  let m := exponent ε
  rintro (j | d | r)
  · exact Decorated.indicators hf j
  · have h := Protocol.observe (ref := refScore P L w m d)
      (fun lt hc ho _ => score_eq P L w d ho hc (by omega))
      (Decorated.observe_accepts (Coordinates.score P L w m d) hz)
    exact h.trans (fold_score P L w m hp d)
  · have h := Protocol.observe (ref := refCost P L w m)
      (fun _ _ _ ha => cost_eq P L w ha)
      (Decorated.observe_accepts (cost P L w m) hz)
    exact h.trans (fold_cost P L w m hp)

theorem encodes (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    Flow.Encodes (grammar P U w) (outputs P U w) (features P U w) := by
  constructor
  · intro z hz
    obtain ⟨x,hx,hp,hf⟩ := Ordinary.sound (Decorated.forget_accepted hz)
    exact ⟨_,agrees P U w hz hx hp hf⟩
  · rintro ⟨⟨x,X⟩,hx,T,hp,heq⟩
    change P.Accepted x at hx
    change Scale.permitted P U x T at hp
    change X = Scale.decoded hp at heq
    subst X
    obtain ⟨y,hy,hy',hf⟩ := Ordinary.complete (X := Ordinary.integerTable P U)
      (Scale.digits_pos (by positivity : 0 < ε/2) (by linarith)) hx hp
    subst T
    have ha := Protocol.complete P (Scale.levels P U) w (exponent ε) hn hp
    obtain ⟨z,hz,hz',_⟩ := Decorated.complete hy ha
    subst y
    exact ⟨z,hz,agrees P U w hz hx hp hf⟩

variable [Fintype A] [Fintype S]

def polytope := Flow.projected (grammar P U w) (outputs P U w)
  (fun _ => 324 / 2^exponent ε * mass w)

theorem fixed_weights (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (hu : Scale.Certified P U) :
    near w ε (jointHull P) (polytope P U w) ∧ near w ε (polytope P U w) (jointHull P) :=
  Flow.weighted_flow (grammar P U w) P U _ w hu hn (resolution_bound he)
    (outputs P U w) (encodes P U w hn he he')

end
end IntervalSums.Compact
