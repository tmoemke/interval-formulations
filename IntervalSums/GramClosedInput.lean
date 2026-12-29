/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramModel
public import IntervalSums.GramTurnInput
public import IntervalSums.GramExtraReaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Grammar alphabets and prices without a real reduction as input
-/
namespace IntervalSums.Signed.Gram.Input
open Enumerate TurnRead Scale.Rational

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] {P : Instance n A S I Z}
    {μ : I → ℝ} (d : Gram.Input P μ) (ε : ℚ) (q : Enumerate.Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (k : ℕ)

local notation "V₀" => d.model ε q hn he he'
local notation "proof₀" => d.matches ε q hn he he'

def modelPrices : PriceData P (Scale.levels P V₀) (fun _ => 0) :=
  d.prices ε q proof₀

def modelRoot [DecidablePred P.initial] [DecidablePred P.final] :
    DecidablePred (base P V₀ k).root :=
  d.root ε q proof₀ k

def modelNodes (s : Enumerate.Input S) :
    Fintype (Grammar.Nodes n (V₀).H (Scale.digits ε) k S) :=
  d.vertices ε q proof₀ k he he' s

def modelTuples [DecidableEq S] [∀ i s a v, Decidable (P.transition i s a v)]
    (s : Enumerate.Input S) (a : Enumerate.Input A) :
    Fintype (Choice P V₀ k) :=
  d.choices ε q proof₀ k he he' s a

end IntervalSums.Signed.Gram.Input
