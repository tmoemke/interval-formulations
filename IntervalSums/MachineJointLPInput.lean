/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointRows
public import IntervalSums.MachineGramBudgetPrint
public import IntervalSums.MachineVectorTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The raw common-path formulation input -/

namespace IntervalSums.Machine.JointLP
open Words CutPaths CutGraph CutLocal VectorLP
open Enumerate (Input)

structure Extra (V G S J Z : Type) (n : ℕ) where
  W : Instance (n+1) G S J Z
  ν : J → ℝ
  d : Signed.Gram.Input W ν
  vs : Input V
  η : Rat
  power : Signed.Gram.Parameters.Power
  qs : Input J
  zs : Input Z
  key : J → Tape
  code : Z → Tape
  key_inj : Function.Injective key
  he : 0 < η
  h1 : η ≤ 1

namespace Extra
variable {V G Y C I D A S J Z : Type} {n B : ℕ}
    (a : Extra V G S J Z n) (p : Signed V G Y C I D A n)

def aux : Joint.Aux V G S J Z n :=
  ⟨a.W,a.d.toData,a.vs,a.η,fun _ => 0,a.qs,a.zs,a.key,a.code,a.key_inj,a.he,a.h1⟩

def row (v : J) := Frame.encode (ratField (a.d.mass v))
  (Frame.encode (field (a.d.endpoints (v,false))) (field (a.d.endpoints (v,true))))

def extra := Frame.encode (ratField (GramLP.exponent a.power))
  (Frame.encode (table a.row a.qs.data) (a.aux.extra p))

def source (μ : I → Rat) (q : ℕ) := Frame.encode (VectorLP.input p μ q) (a.extra p)

variable [Fintype C] [DecidableEq C] [Fintype I] (B : ℕ)

def vertices : Input (V × State C p.u B) where
  data := a.vs.data.product (CutGraph.Enumeration.states p.u B p.cs.data)
  nodup := a.vs.nodup.product (Path.Counter.states_nodup p.cs)
  complete s := List.mem_product.mpr ⟨a.vs.complete s.1,
    CutGraph.Enumeration.states_complete p.cs.complete s.2⟩

variable (T : Tables C I) (ω : I → Rat) (δ : Rat)

def scalar := CutJoint.scalar (program p B T ω δ).net Prod.fst a.W

def liftData : Signed.Gram.Input (a.scalar p B T ω δ) a.ν :=
  ⟨⟨fun j e => a.d.contribution j e.1,a.d.scale,a.d.index,a.d.cuts,a.d.score,
    fun j e => a.d.contribution_eq j e.1,a.d.scale_eq,a.d.index_eq,a.d.cuts_eq,a.d.score_eq⟩,
    a.d.endpoints,a.d.mass,a.d.endpoints_eq,a.d.mass_eq⟩

def request : GramLP.Request (V × State C p.u B) (Edge G C p.u B) J Z (n+1) where
  P := a.scalar p B T ω δ
  μ := a.ν
  d := a.liftData p B T ω δ
  ε := a.η
  power := a.power
  ss := a.vertices p B
  aa := (program p B T ω δ).graph.names.order
  qs := a.qs
  zs := a.zs
  sk := (program p B T ω δ).graph.names.node
  ak := (program p B T ω δ).graph.names.edge
  key := a.key
  code := a.code
  sk_inj := (program p B T ω δ).graph.names.node_inj
  ak_inj := (program p B T ω δ).graph.names.edge_inj
  key_inj := a.key_inj
  hn := Nat.succ_pos _
  he := a.he
  h1 := a.h1

end Extra
end IntervalSums.Machine.JointLP
