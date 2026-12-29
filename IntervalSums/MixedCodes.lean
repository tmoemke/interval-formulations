/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedData
public import IntervalSums.MixedOriginal
public import IntervalSums.AdaptiveCapProductPT
public import IntervalSums.MachineScaleLogic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Encodings for the interval choices
Raw records carry search information, including the two reports of
each possible admission. Binary state identifiers omit the report tables.
-/
namespace IntervalSums.MixedPivot
open MixedService Machine CutPaths Adaptive Adaptive.Cap

structure Case where
  V : Type
  G : Type
  I : Type
  n : ℕ
  X : MixedService.Input V G I n
  fin : Fintype I
  eq : DecidableEq I
  B : ℕ
  ε : ℝ
  T : Tables Unit I
  μ : I → ℝ
  P : Config n
  data : @Data V G I n X fin B ε T μ
  key : Letter G n B → Tape
  es : Enumerate.Input (Letter G n B)
  inj : Function.Injective key

attribute [instance] Case.fin Case.eq

namespace Case
noncomputable section
variable {n : ℕ} (C : Case)

def block (K : Block n) :=
  Frame.encode (field K.1.val) (Frame.encode (field K.2.1.val) [K.2.2])

def pivot (p : Pivot C.X C.B) :=
  Frame.encode (block p.block) (C.data.letter C.key p.edge)

def pivotKey (p : Pivot C.X C.B) :=
  Frame.encode (block p.block) (C.key p.edge)

def node : Node C.X C.B → Tape
  | .inl K => Frame.encode [false] (block K)
  | .inr ⟨p,k⟩ => Frame.encode [true] (Frame.encode (C.pivotKey p) (field k.val))

def raw : Act C.X C.B → Tape
  | .inl (p,e) => Frame.encode [false] (Frame.encode (C.pivot p) (C.data.letter C.key e))
  | .inr (.inl ⟨p,k,y⟩) => Frame.encode [true] (Frame.encode [false]
      (Frame.encode (C.pivot p) (Frame.encode (field k.val)
        (Frame.encode [y] (C.data.ask (p.offers.get k))))))
  | .inr (.inr p) => Frame.encode [true] (Frame.encode [true] (C.pivot p))

def capacities :=
  table (fun j : Fin (C.n+1) => Frame.encode (field j.val) (field (C.P.u j.val)))
    (List.finRange (C.n+1))

def input :=
  Frame.encode (params C.P) (Frame.encode (ticks C.n) (Frame.encode C.capacities
    (C.data.input C.key C.es.data)))

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}

theorem len_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => ticks ((D i).n+1)) :=
  (h.right.left.append (PT.const h.input (ticks 1))).eq (fun _ => ticks_append _ _)

theorem es_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => table ((D i).data.letter (D i).key) (D i).es.data) :=
  h.right.right.right.right

theorem offers_pt {p : (i : ι) → Pivot (D i).X (D i).B}
    (h : PT R x (fun i => (D i).input)) (g : PT R x (fun i => (D i).pivot (p i))) :
    PT R x (fun i => table (D i).data.ask (p i).offers) := by
  classical
  let l := fun i => ordered (D i).I
  have ht : PT R x (fun i => table (D i).data.ask (l i)) := h.right.right.right.left
  apply ht.filterRows (fun i a => decide ((p i).Eligible a))
  have z := ht.localInput
  have hp := z.right.comp (g.pull (fun j : StepIndex l => j.1))
  have r := hp.right.right
  have m := z.left.right
  have hit := (m.left.ltNat r.left).decAnd (r.left.decNatLe m.right.left)
  have incl := (hp.left.left.decNatLe m.left).decAnd
    (m.right.left.decNatLe hp.left.right.left)
  have lit : PT _ _ (fun j : StepIndex l => [decide ((p j.1).lit = true)]) :=
    r.right.right.left.eq (fun _ => by simp [Pivot.lit])
  apply (lit.decAnd (hit.decAnd incl)).eq
  intro j
  simp [Pivot.Eligible,interval,Cell.Has,Cell.Sub,cell,Pivot.pos]

end
end Case
end IntervalSums.MixedPivot
