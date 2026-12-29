/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PortSystem
public import IntervalSums.PairDraw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State laws for two arguments at a common target

An incoming state can carry a list, or just a verification transcript
when the computation starts here. The other two ports use their own
child lists. The encoding of a state is allowed to include any fixed
data for that edge. Neither the selector nor the other lists are made
available to a child.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Flow Flow.System Layout Draw Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {U V D X I C : Type} {q t l a b : ℕ}

structure Store (D X I C : Type) (q t l : ℕ) where
  input : (I ⊕ C → PairMarked X q l) → D
  output : ∀ j, (Child q t l j → PairMarked X q l) → D

namespace Store
variable (s : Store D X I C q t l)

def tag (w : PairRecord X I C q t l) : Port → D
  | .source => s.input w.source
  | .left => s.output false (fun j => w.children ⟨false,j⟩)
  | .right => s.output true (fun j => w.children ⟨true,j⟩)

def encode (v : V) (w : PairRecord X I C q t l) :=
  Ports.make v (s.tag w) w

variable [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ j, Nonempty (I ↪ Child q t l j)]
    (μ : Law Bool) (v : Bool → Law X) (code : X → PairMarked X q l)

def report : Port → Law D
  | .source => ((((μ.bind v).map code).iid (I ⊕ C)).map s.input)
  | .left => (((v false).map code).iid (Child q t l false)).map (s.output false)
  | .right => (((v true).map code).iid (Child q t l true)).map (s.output true)

omit [Fintype X] [∀ j, Nonempty (I ↪ Child q t l j)] in
theorem report_normal (hμ : μ.Normal) (hv : ∀ j, (v j).Normal) (i : Port) :
    (s.report μ v code i).Normal := by
  cases i with
  | source => exact Law.iid_normal _ (show ((μ.bind v).map code).Normal from Law.bind_normal hμ hv)
  | left => exact Law.iid_normal _ (show ((v false).map code).Normal from hv false)
  | right => exact Law.iid_normal _ (show ((v true).map code).Normal from hv true)

variable (G : Grid a q l) (G' : Grid b q l)
    (x : Fin (perfect a).size → ℝ) (x' : Fin (perfect b).size → ℝ)
    (cut cut' : X → ℝ) (u : (I ⊕ C) ≃ Fin (slots q t l))

theorem marginal (hμ : μ.Normal) (hv : ∀ j, (v j).Normal) (i : Port) (f : D → ℝ) :
    (Draw.experiment μ v q t l).avg (fun z => f (s.tag (pairTruth G G' x x' cut cut' u z) i)) =
      (s.report μ v (pairCode G G' x x' cut cut') i).avg f := by
  cases i with
  | source => exact pair_parent_law G G' x x' cut cut' u μ v hv (fun y => f (s.input y))
  | left => exact pair_child_law G G' x x' cut cut' u μ v hμ hv false (fun y => f (s.output false y))
  | right => exact pair_child_law G G' x x' cut cut' u μ v hμ hv true (fun y => f (s.output true y))

end Store

def state [Fintype D] (u : U) (law : Law D) (hn : law.Normal) : Roles (U × D) where
  I := Unit
  finite := inferInstance
  eq := inferInstance
  X _ := D
  values _ := inferInstance
  draw _ := law
  normal _ := hn
  encode y := (u,y ())

end
end IntervalSums.Upper.NamedKey.GridFit
