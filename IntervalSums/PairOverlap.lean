/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairTarget
public import IntervalSums.PairAddressCopy
public import IntervalSums.PairLengths

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared observations and address labels at the two ends of an edge

The parent restricts its verification data. The child reads its own
verification data directly. Their common labelled list uses only the
physical interval and the address group on the shared edge.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Anchor.Subdivision
  Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band Draw Flow Flow.System Origin
noncomputable section

set_option synthInstance.maxSize 2048

attribute [local instance] Policy.fin

variable {m P n r d t l : ℕ} {Ω X I C F : Type} {k k' : Fin (Full.cap m)}
  (A : Origin P Ω k) (B : Origin P Ω k') (p p' : Policy)
  (s a : Scope k) (s' a' : Scope k') (ht : t ≤ d) (hl : l ≤ d)
  (ha : d ≤ m-k.val/2) (hb : d ≤ m-k'.val/2)

def Origin.narrow (h : a.K ⊆ s.K) (v : A.Trace s) : Option (A.Trace a) :=
  if he : ∃ w : A.Trace a, EdgeTrace.Child h v w then some he.choose else none

theorem Origin.narrow_scan (h : a.K ⊆ s.K) (ω : Ω) :
    A.narrow s a h (A.scan p s ω) = some (A.scan p a ω) := by
  have hc : EdgeTrace.Child h (A.scan p s ω) (A.scan p a ω) :=
    (A.W ω).trace_child (A.hz ω) p.α p.u A.seed (perfect_scale _ a.pos)
      (perfect_scale _ s.pos) a.room s.room h
  unfold narrow
  split
  · rename_i h
    exact congrArg some (EdgeTrace.child_unique h.choose_spec hc)
  · rename_i h
    exact (h ⟨_,hc⟩).elim

namespace Target

def transfer (h : a.K ⊆ s.K) (h' : a'.K ⊆ s'.K) (z : Data A B s s') :
    Option (Data A B a a') :=
  (A.narrow s a h z.1).bind fun x => (B.narrow s' a' h' z.2).map (fun y => (x,y))

theorem transfer_selected (h : a.K ⊆ s.K) (h' : a'.K ⊆ s'.K) (ω : Ω) :
    transfer A B s a s' a' h h' (selected A B p p' s s' ω) =
      some (selected A B p p' a a' ω) := by
  simp only [transfer,selected,Origin.narrow_scan,Option.bind_some,Option.map_some]

variable (gate : Ω → Prop) (header : Fin 4 → Context n m P r)
    (cut cut' : X → ℝ) (u : (I ⊕ C) ≃ Fin (slots (2^d) t l))

def forecast (z : Data A B (full k) (full k')) :=
  pairCode (Grid.dyadic hl ha) (Grid.dyadic hl hb)
    (z.1.proxyAt p.α p.u A.seed) (z.2.proxyAt p'.α p'.u B.seed) cut cut'

theorem forecast_actual (ω : Ω) :
    forecast A B p p' hl ha hb cut cut' (selected A B p p' (full k) (full k') ω) =
      label A B p p' hl ha hb cut cut' ω :=
  congrArg₂ (fun x y => pairCode (Grid.dyadic hl ha) (Grid.dyadic hl hb) x y cut cut')
    (A.predict p ω) (B.predict p' ω)

theorem at_start (z : Data A B (full k) (full k')) (ω : Ω)
    (hz : (batch A B p p' (full k) (full k') ht hl ha hb gate header cut cut' u z).view.mass ω ≠ 0) :
    (batch A B p p' (full k) (full k') ht hl ha hb gate header cut cut' u z).code ω =
      forecast A B p p' hl ha hb cut cut' z := by
  rw [batch_mass] at hz
  have hh : gate ω ∧ z = selected A B p p' (full k) (full k') ω := by
    by_contra hn
    exact hz (if_neg hn)
  rw [batch_code,hh.2,forecast_actual]

end Target
end
end IntervalSums.Upper.NamedKey.GridFit
