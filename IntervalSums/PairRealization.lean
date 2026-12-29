/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairPorts
public import IntervalSums.PairInputs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Realizing the paired experiment on an enlarged tuple

The private record is encoded separately from each edge. In particular
the type of that record may be embedded in a common finite type for all
tuple shapes.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.PairInputs
open Classical Flow Flow.System Layout Draw Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e q t l : ℕ} {Ω J X I C U V D M : Type}
    {L : Layout n m P r e Ω J}
    (p : PairInputs L X I C q t l) (ω : Ω)

abbrev code := pairCode p.G₁ p.G₂ (p.x₁ ω) (p.x₂ ω) p.cut₁ p.cut₂
abbrev truth := pairTruth p.G₁ p.G₂ (p.x₁ ω) (p.x₂ ω) p.cut₁ p.cut₂ p.u

variable [Fintype D] [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ j, Nonempty (I ↪ Child q t l j)]
    (μ : Law Bool) (v : Bool → Law X) (hμ : μ.Normal) (hv : ∀ j, (v j).Normal)
    (s : Store D X I C q t l) (G : System U V) (w : V)
    (pack : PairRecord X I C q t l → M)
    (edge : U → Law D) (hn : ∀ u, (edge u).Normal)

def encode (y : PairRecord X I C q t l) := Ports.make w (s.tag y) (pack y)

def realize (agree : ∀ i u, G.port w i = some u → ∀ f,
    (s.report μ v (p.code ω) i).avg f = (edge u).avg f) :
    (p.experiment μ v hμ hv (encode s w pack)).Realization
      (Ports.erase G D M) ω w (fun u => state u (edge u) (hn u)) where
  build z := encode s w pack (p.truth ω (z ()))
  correct _ _ := p.correct μ v hμ hv (encode s w pack) ω _
  projects _ _ := rfl
  uses i u hu := {
    role := Function.Embedding.refl Unit
    read := fun _ d => s.tag (p.truth ω d) i
    marginal := fun _ f =>
      (s.marginal μ v p.G₁ p.G₂ (p.x₁ ω) (p.x₂ ω) p.cut₁ p.cut₂ p.u hμ hv i f).trans
        (agree i u hu f)
    keeps := fun _ _ => Ports.present G hu _ _ }

end
end IntervalSums.Upper.NamedKey.GridFit.PairInputs
