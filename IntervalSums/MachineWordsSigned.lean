/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsBridge
public import IntervalSums.MachinePathLayout

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A finite input for signed optimization

The tape contains the ordinary layered graph, the rational query data,
the original arc coefficients and score descriptions. In particular it
contains neither an expanded state nor a candidate list. The fields
of the structure below also specify the mathematical interpretation
of the data and the assumptions used for the accuracy guarantee.
-/

namespace IntervalSums.Machine.Words
open CutGraph CutConstruct CutParameters CutLocal Dyadic Path.Counter

structure Signed (V G Y C I D A : Type) (n : ℕ) where
  X : Data Y C I D A n
  Z : Problem G C I D n
  ε : ℚ
  P : Base (X.build ε) V G
  label : D → G → A
  check : Fin (n+1) → G → Bool
  cs : Enumerate.Input C
  gs : Enumerate.Input G
  qs : Enumerate.Input I
  ds : Enumerate.Input D
  ck : C → Tape
  key : I → Tape
  node : V → Tape
  edge : G → Tape
  code : D → G → Tape
  ck_inj : Function.Injective ck
  key_inj : Function.Injective key
  node_inj : Function.Injective node
  edge_inj : Function.Injective edge
  positive : 0 < ε
  atMostOne : ε ≤ 1
  models : Z.Models X label
  reads : ReadsArc (X.build ε) P.arc label
  checks : P.graph.Checks check

namespace Signed
section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)

def u := p.X.g n
def prepared := p.Z.prepare p.u p.ε

theorem a_le (v : I) : p.Z.a v ≤ n := by
  rw [p.models.left]
  exact (p.X.hab v).trans (p.X.hbn v)

theorem b_le (v : I) : p.Z.b v ≤ n := by
  rw [p.models.right]
  exact p.X.hbn v

variable [Fintype C] [Fintype I]

noncomputable def B := rank C I (height p.u) (resolution p.ε) p.ε

theorem B_eq : p.B = CutSize.signedWidth (Fintype.card I) (Fintype.card C) p.u p.ε :=
  Bridge.rank_eq C I p.u p.ε

variable [Fintype D] [DecidableEq I]

noncomputable def candidates := lists (p.X.build p.ε) p.prepared p.ε

noncomputable def layout : Layout V G C p.u p.B n :=
  ⟨p.cs,p.gs,p.ck,p.node,p.edge,p.ck_inj,p.node_inj,p.edge_inj,p.P.graph.src,
    p.P.graph.dst,p.check,p.P.inc,Rational.reward p.prepared p.candidates⟩

end

section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)

def endpoints :=
  assoc p.edge (fun g => Frame.encode (p.node (p.P.graph.src g)) (p.node (p.P.graph.dst g))) p.gs.data

def layers := table (fun j => assoc p.edge (fun g =>
  Frame.encode [p.check j g] (increments p.cs.data (incAt (fun k => p.P.inc k g) j))) p.gs.data)
  (List.finRange (n+1))

def graph := Frame.encode (table p.ck p.cs.data) (Frame.encode p.endpoints p.layers)

def input :=
  Frame.encode p.graph (Frame.encode (table p.key p.qs.data)
    (Frame.encode (argument p.Z p.key p.cs.data p.qs.data p.ds.data p.X.g p.ε)
      (Frame.encode (Reward.originals p.Z.orig p.edge p.gs.data)
        (Reward.prices p.prepared p.key p.edge p.code p.ds.data p.gs.data))))

end

theorem ordered {A : Type} (ls : Enumerate.Input A) : Mass.Order ls.data :=
  ⟨ls.nodup,ls.complete⟩

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))

theorem layout_pt (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).layout.input) := by
  unfold input at h
  exact h.left

omit [∀ i, Fintype (C i)] [∀ i, Fintype (I i)] [∀ i, Fintype (D i)]
  [∀ i, DecidableEq (I i)] in
theorem slots (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => field (p i).u) := by
  unfold input argument at h
  exact lastSlot h.right.right.left.right.left

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)] in
theorem bits (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => field (p i).B) := by
  have hu := slots p h
  unfold input graph argument at h
  have hm := h.right.left.size.countNat.eq (z := fun i => field (Fintype.card (I i)))
    (fun i => by rw [(ordered (p i).qs).length])
  have hd := h.left.left.size.countNat.eq (z := fun i => field (Fintype.card (C i)))
    (fun i => by rw [(ordered (p i).cs).length])
  exact (signedWidthPT hu hm hd h.right.right.left.left).eq (fun i => by rw [(p i).B_eq])

def states (i : ι) :=
  Path.Counter.count (p i).u (CutSize.signedWidth (Fintype.card (I i)) (Fintype.card (C i))
    (p i).u (p i).ε) (Fintype.card (C i))

omit [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)] in
theorem count_le (ht : Bound R (states p)) :
    Bound R (fun i => Path.Counter.count (p i).u (p i).B (p i).cs.data.length) :=
  ht.mono (fun i => by rw [(p i).B_eq,(ordered (p i).cs).length]; exact le_rfl)

variable [∀ i, Nonempty (C i)]

theorem book (h : PT R x (fun i => (p i).input)) (ht : Bound R (states p)) :
    PT R x (fun i => Book.data (p i).prepared (p i).ck (p i).key
      (p i).cs.data (p i).qs.data (p i).candidates) := by
  unfold input graph at h
  have hw : Bound R (fun i => 2^(CutSize.signedWidth (Fintype.card (I i))
      (Fintype.card (C i)) (p i).u (p i).ε)) := ht.mono (by
    intro i
    have hh : 0 < Fintype.card (C i) := Fintype.card_pos
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_self_pow hh.ne' _))
  apply (Book.prepare (W := fun i => (p i).Z) (fun i => ordered (p i).ds)
    (fun i => ordered (p i).cs) (fun i => ordered (p i).qs) (fun i => (p i).key_inj)
    (fun i => (p i).a_le) (fun i => (p i).b_le)
    h.left.left h.right.left h.right.right.left hw).eq
  intro i
  unfold candidates prepared u
  rw [Bridge.tables_eq (p i).models]

def evaluator :=
  Evaluates (fun i => (p i).prepared) (fun i => (p i).code) (fun i => (p i).cs.data)

theorem rewards (he : evaluator p) (h : PT R x (fun i => (p i).input))
    (ht : Bound R (states p)) : Local (fun i => (p i).layout) R x := by
  have hb := book p h ht
  unfold input at h
  intro κ ix y j e hy hj hedge
  exact Reward.from_tables (j := j) (e := e) (name := fun t => (p (ix t)).edge)
    (T := fun t => (p (ix t)).candidates) (Reward.reindex he ix)
    (fun t => ordered (p (ix t)).ds) (fun t => ordered (p (ix t)).cs)
    (fun t => ordered (p (ix t)).qs) (fun t => (p (ix t)).ck_inj)
    (fun t => (p (ix t)).key_inj)
    (fun t => Bridge.length (X := (p (ix t)).X) (Z := (p (ix t)).Z) (p (ix t)).ε)
    hj (hy.comp (hb.pull ix)) hedge (fun t => ordered (p (ix t)).gs)
    (fun t => (p (ix t)).edge_inj) (hy.comp (h.right.right.right.left.pull ix))
    (hy.comp (h.right.right.right.right.pull ix))

end Signed
end IntervalSums.Machine.Words
