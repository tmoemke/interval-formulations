/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointTable
public import IntervalSums.PhysicalRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared marks in a local table

The raw answer at a mark contains both its leaf name and its local
number. This also decodes a position when the probe request is empty.
If a pivot is visible in both records, its names must coincide and
all of its recorded answers must agree with the given number.
-/
namespace IntervalSums.Comparison.Pivot.Band.Indexed
open Finset Classical Labels.Multi Labels.Multi.Joint Anchor.Search Requests
noncomputable section

variable {m d U a b s h : ℕ} {hU : 0 < U} {x : Requests} {Z B : Type}
    [Fintype Z] [Nonempty Z] [Fintype B] (G : Cells Z m d) (A : Cells.Admission x Z)
    (t : Seed U hU) (F : Scale x m a b s) (α r : Z → B → ℝ)
    {H : Finset (Fin x.size)} (E : Observation H s b U (G.Descriptor A))

def searchRead :=
  E.experiment (base (G.forget A) s b U) t F (G.rules α r (G.name A))

theorem reads (hh : H.card ≤ s) :
    Reads (space (G.forget A) s b U) (searchRead G A t F α r E) := by
  intro w hw
  exact E.good_rows _ t F _ (G.sorted α r _ (G.visible A s)) hh w hw.nonneg
    (hasRows G A α r H ⟨hw.nonneg,hw.eqs⟩)

abbrev Keys (x : Requests) (h d : ℕ) (Z : Type) := Panel (Fin x.size) (Z × Number d) h

def rawRead {x : Requests} (_ : Fin x.size) (y : Z × Number d) := G.V y.1 y.2

def agrees (u : Keys x h d Z × Index x s b U (G.Descriptor A)) : Prop :=
  match u with
  | (some ⟨K,y⟩,some ⟨J,v,e⟩) =>
    (∀ i j : K.val, x.leftOf i.val j.val → (y i).1 = (y j).1 → (y i).2 ≤ (y j).2) ∧
    ∀ i : K.val, ∀ _hi : i.val ∈ x.kept J.val,
      (y i).1 = G.name A J.val v i.val ∧
      ∀ l j q p, e.val ((i.val,l),j) = some (q,p) → p = truthful t (y i).2 q
  | _ => False

def localSpace (s b h : ℕ) :=
  checks (Joint.joint (Panel.space x.leftOf (rawRead G) h) (space (G.forget A) s b U))
    (agrees G A t)

def localRead (h : ℕ) :=
  (Experiment.raw x.leftOf (Panel.allows h) (rawRead G) (Panel.encode h)).parallel
    (searchRead G A t F α r E)

theorem local_reads (h : ℕ) (hh : H.card ≤ s) :
    Reads (localSpace G A t s b h) (localRead G A t F α r E h) :=
  ((panel x.leftOf (rawRead G) h).parallel (reads G A t F α r E hh)).checked _

end
end IntervalSums.Comparison.Pivot.Band.Indexed
