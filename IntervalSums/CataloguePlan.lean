/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueEdges
public import IntervalSums.CatalogueRound
public import IntervalSums.TurnReadExact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Constructing a rounding plan from decorated interval transitions

A local test for each ordinary decorated tuple supplies all the enlarged
counts at once. The letter tests and the decoding of a word are inherited
from the ordinary interval grammar. A default word is used only to make
decoding total on malformed trees.
-/
namespace IntervalSums.Upper.NamedKey.Program
open Classical Finset Flow Flow.System Signed Mixed
noncomputable section

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

variable {n m P r e H d : ℕ} {S A I D J B U T : Type}
    {X : Instance n A S I D} {Z : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules B}

variable {G : System U T}
    (p : Projection G (Decorated.grammar X Z δ H d W))

def emitLetter (i : Fin n × A) (t : T) := Ordinary.indicator i (Decorated.base (p.tuple t))

theorem has_word (y : Flow.Tree T) (hy : G.Accepted y) :
    ∃ x : AcceptedWord X, ∀ i, y.total (emitLetter p i) = letters x.val i := by
  obtain ⟨hw,_⟩ := Decorated.sound (p.accepted hy)
  obtain ⟨x,hx,_,he⟩ := Ordinary.sound hw
  refine ⟨⟨x,hx⟩,fun i => ?_⟩
  exact (y.map_total p.tuple _).symm.trans (Decorated.indicators he i)

def word (x₀ : Word n A) (y : Flow.Tree T) : Word n A :=
  if h : G.Accepted y then (has_word p y h).choose.val else x₀

variable [Fintype A] [Fintype S] [Fintype B] [DecidableEq B] [Fintype U] [Fintype T]
    [DecidableEq U] [DecidableEq T]
    {L : Layout n m P r e (AcceptedWord X × Fin (2^H)) J}
    {x : AcceptedWord X × Fin (2^H) → Flow.Tree (Decorated.Tuple X Z δ H d W)}
    {C : Decorated.Tuple X Z δ H d W → L.Choices T}

def fromEdges (x₀ : Word n A) (E : Layout.Edges p x C)
    (hx : ∀ z i, (Decorated.forget (x z)).total (Ordinary.indicator i) = letters z.1.val i)
    (score : T → ℝ) : Plan X L where
  U := U
  T := T
  states := inferInstance
  tuples := inferInstance
  eqS := inferInstance
  eqT := inferInstance
  G := G
  separated := p.rootsSeparate (TurnRead.separated W)
  law z := (E.feasible z).law
  normal z := (E.feasible z).normal
  support z := (E.feasible z).supports
  terms := Layout.Choices.terms C
  counts t z := E.counts z t
  emit := emitLetter p
  decode := word p x₀
  accepted y hy := by
    rw [word,dif_pos hy]
    exact (has_word p y hy).choose.property
  letter y hy i := by
    rw [word,dif_pos hy]
    exact (has_word p y hy).choose_spec i
  exact z i := (E.project z (fun t => Ordinary.indicator i (Decorated.base t))).trans
    ((Decorated.total_indicator (x z) i).trans (hx z i))
  score := score

variable [Fintype D] [Fintype I] [Nonempty I] {μ : I → ℝ} (p₀ : Exponent) {ε : ℝ}

omit [Fintype S] in
/-- If there is no accepted word the LP is empty. In particular we need
no default letter and no nonemptiness hypothesis on the alphabet. -/
theorem empty (L : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ) (Y : AcceptedWord X → D → ℝ)
    (he : IsEmpty (AcceptedWord X)) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hε : 0 ≤ ε) :
    Approx (fun i => (X.addr i).index) μ p₀ ε (jointHull X) (region X (records X L a h) Y) := by
  letI := he
  refine Signed.approximation X _ _ p₀ hμ hs hε (nonneg X L a h) (fun ω => isEmptyElim ω) ?_
  intro s ht
  simp at ht

end
end IntervalSums.Upper.NamedKey.Program
