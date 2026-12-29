/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointCorrect
public import IntervalSums.MachineScalarRawTime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An original input for the joint signed optimization problem

Add vertex names and the second score family to a vector input.
The position table on this input still has one column per original
arc. The expanded rows are computed from that table on tape.
-/

namespace IntervalSums.Machine.Joint
open Words CutLocal Path.Counter
open Enumerate (Input)
noncomputable section

structure Aux (V G S J Z : Type) (n : ℕ) where
  W : Instance (n+1) G S J Z
  d : Enumerate.Data W
  vs : Input V
  η : Rat
  v : Z → Rat
  qs : Input J
  zs : Input Z
  key : J → Tape
  code : Z → Tape
  key_inj : Function.Injective key
  he : 0 < η
  h1 : η ≤ 1

namespace Aux
variable {V G Y C I D A S J Z : Type} {n : ℕ}
    (a : Aux V G S J Z n) (p : Signed V G Y C I D A n)

def contributions :=
  table (fun j => assoc p.edge (fun g => ratField (a.d.contribution j g)) p.gs.data)
    (List.finRange (n+1))

def scores := Frame.encode (ScalePT.queries a.d a.key a.qs)
  (Frame.encode (ScalePT.addresses a.d a.key a.v a.zs) (table a.code a.zs.data))

def extra := Frame.encode (table p.node a.vs.data)
  (Frame.encode (ratField a.η) (Frame.encode (a.contributions p) a.scores))

def input := Frame.encode p.rawInput (a.extra p)

variable [Fintype C] [Fintype I]

def liftData : Enumerate.Data (scalar p a.W) :=
  ⟨fun j e => a.d.contribution j e.1,a.d.scale,a.d.index,a.d.cuts,a.d.score,
    fun j e => a.d.contribution_eq j e.1,a.d.scale_eq,a.d.index_eq,a.d.cuts_eq,a.d.score_eq⟩

variable [DecidableEq C]

def vertices : Input (V × State C p.u p.B) where
  data := a.vs.data.product (CutGraph.Enumeration.states p.u p.B p.cs.data)
  nodup := a.vs.nodup.product (states_nodup p.cs)
  complete s := List.mem_product.mpr ⟨a.vs.complete s.1,
    CutGraph.Enumeration.states_complete p.cs.complete s.2⟩

variable [Fintype D] [DecidableEq I]

def request : ScalarRaw.Request (V × State C p.u p.B) (Letter p) J Z (n+1) where
  P := scalar p a.W
  d := a.liftData p
  ε := a.η
  w := a.v
  c := price p
  ss := a.vertices p
  aa := p.layout.names.order
  qs := a.qs
  zs := a.zs
  sk := p.layout.names.node
  ak := p.layout.names.edge
  key := a.key
  code := a.code
  sk_inj := p.layout.names.node_inj
  ak_inj := p.layout.names.edge_inj
  key_inj := a.key_inj
  hn := Nat.succ_pos _
  he := a.he
  h1 := a.h1

theorem transition (j : Fin (n+1)) (s : V × State C p.u p.B) (e : Letter p)
    (t : V × State C p.u p.B) :
    (p.layout.plan.allow j e = true ∧ p.layout.plan.src e = s ∧ p.layout.plan.dst e = t) ↔
      (a.request p).P.transition j s e t :=
  and_congr_left' (p.P.checkExpansion_spec p.B p.checks j e)

end Aux
end
end IntervalSums.Machine.Joint
