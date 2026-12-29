/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ListRouting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading paired lists from equal sheets

These facts hold for arbitrary local records. The selector and the
private part of a draw are immaterial. A present envelope carries the
three list parameters and every paired address in slot order. Absence
determines only that the gate is closed.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Envelope
open Classical Flow Flow.System Draw PatternRoles
noncomputable section

variable {m d d' t t' l l' : ℕ} {X I C : Type}

abbrev Marks (X : Type) (d t l : ℕ) :=
  Fin (slots (2^d) t l) → PairMarked X (2^d) l

/-- Slot order of one port in the tuple's arbitrary record. The two
output ports are in grammar order, also for unary transitions. -/
def portMarks (order : (I ⊕ C) ≃ Fin (slots (2^d) t l))
    (y : PairRecord X I C (2^d) t l) : ∀ i, Marks X d (t + portStep i) l
  | .source => y.source ∘ order.symm
  | .left => fun j => y.children ⟨false,j⟩
  | .right => fun j => y.children ⟨true,j⟩

theorem portMarks_child (order : (I ⊕ C) ≃ Fin (slots (2^d) t l))
    (y : PairRecord X I C (2^d) t l) (b : Bool) :
    HEq (portMarks order y (Wire.side b))
      (fun j : Fin (slots (2^d) (t+1) l) => y.children ⟨b,j⟩) := by
  cases b <;> rfl

theorem tag_emit (hd : d ≤ m) (hl : l ≤ m) (ht : t ≤ m)
    (gate : Port → Bool) (order : (I ⊕ C) ≃ Fin (slots (2^d) t l))
    (y : PairRecord X I C (2^d) t l) (i : Port) (hi : t + portStep i ≤ m+1) :
    (store hd hl ht gate order).tag y i =
      emit hd hl hi (gate i) (portMarks order y i) := by
  cases i <;> rfl

variable {hd : d ≤ m} {hl : l ≤ m} {ht : t ≤ m+1}
    {hd' : d' ≤ m} {hl' : l' ≤ m} {ht' : t' ≤ m+1}
    {g g' : Bool} {z : Marks X d t l} {z' : Marks X d' t' l'}

theorem emit_none_iff : emit hd hl ht g z = none ↔ g = false := by
  cases g <;> simp [emit,send]

theorem send_eq (he : send hd hl ht z = send hd' hl' ht' z') :
    d = d' ∧ l = l' ∧ t = t' ∧ HEq z z' := by
  have h := Option.some.inj he
  have ed : d = d' := congrArg (fun x => x.1.val) h
  have el : l = l' := congrArg (fun x => x.2.1.val) h
  have et : t = t' := congrArg (fun x => x.2.2.1.val) h
  subst d' l' t'
  exact ⟨rfl,rfl,rfl,(Sigma.mk.inj (eq_of_heq (Sigma.mk.inj
    (eq_of_heq (Sigma.mk.inj h).2)).2)).2⟩

structure Matched (g g' : Bool) (z : Marks X d t l) (z' : Marks X d' t' l') : Prop where
  gate : g = g'
  enabled : g = true → d = d' ∧ l = l' ∧ t = t' ∧ HEq z z'

theorem matched (he : emit hd hl ht g z = emit hd' hl' ht' g' z') : Matched g g' z z' := by
  have hg : g = g' := by
    have hh : g = false ↔ g' = false := by rw [← emit_none_iff (hd := hd) (hl := hl)
      (ht := ht) (z := z),he,emit_none_iff]
    cases g <;> cases g' <;> simp_all
  refine ⟨hg,fun ha => ?_⟩
  rw [ha,← hg,ha] at he
  change send hd hl ht z = send hd' hl' ht' z' at he
  exact send_eq he

namespace Matched
variable (h : Matched g g' z z')
include h

theorem empty (he : emit hd hl ht g z = none) : g = false ∧ g' = false :=
  ⟨emit_none_iff.mp he,h.gate.symm.trans (emit_none_iff.mp he)⟩

theorem present (he : emit hd hl ht g z ≠ none) :
    g = true ∧ g' = true ∧ d = d' ∧ l = l' ∧ t = t' ∧ HEq z z' := by
  have hg : g = true := Bool.eq_true_of_not_eq_false (he ∘ emit_none_iff.mpr)
  exact ⟨hg,h.gate.symm.trans hg,h.enabled hg⟩

theorem item (hg : g = true) (i : Fin (slots (2^d) t l))
    (j : Fin (slots (2^d') t' l')) (ij : i.val = j.val) :
    HEq (z i) (z' j) := by
  obtain ⟨rfl,rfl,rfl,he⟩ := h.enabled hg
  rw [eq_of_heq he,Fin.ext ij]

theorem labels (hg : g = true) (i : Fin (slots (2^d) t l))
    (j : Fin (slots (2^d') t' l')) (ij : i.val = j.val) :
    (z i).1 = (z' j).1 ∧ (z i).2.1.val = (z' j).2.1.val ∧
      (z i).2.2.val = (z' j).2.2.val := by
  obtain ⟨rfl,rfl,rfl,he⟩ := h.enabled hg
  rw [eq_of_heq he,Fin.ext ij]
  exact ⟨rfl,rfl,rfl⟩

end Matched
end
end IntervalSums.Upper.NamedKey.GridFit.Envelope

namespace IntervalSums.Upper.NamedKey.PatternRoles.Installation
open Classical Flow Flow.System GridFit
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e : ℕ} {Ω V Z : Type}
    (A : Installation n m P r e Ω V)
    [DecidableEq V] (x : Ω → Flow.Tree V) (v : V) (w : Context n m P r)
    (cut : (A.sites v w).R → Bool → Option Z → ℝ)
    (z : (A.sites v w).watch.Transcript)
    (j : (A.sites v w).R) (gate : Port → Bool)

theorem reserved_tag (y : (A.reservedDraw x v w cut z).Record j) (i : Port) :
    let s := A.sites v w
    let a := s.roles j
    (A.reservedStore x v w cut z j gate).tag y i =
      Envelope.emit (common_le s.distance s.h a)
        (Nat.le_of_lt_succ a.2.2.isLt) (port_depth_le i a)
        (gate i) (Envelope.portMarks (s.order j) y i) := by
  cases i <;> rfl

end
end IntervalSums.Upper.NamedKey.PatternRoles.Installation
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [Fintype Z]
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k) (v : Choice P V k) (w : Key n m M)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k hε hε' v)

local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight
local notation "joint" => pairDraw P V hε hε' μ hμ weighted hn α v w raw z
local notation "route" => listRouting P V hε hε' μ hμ weighted hn weight α hk v w raw z vp
local notation "trees" => pick P V k hε hε'

abbrev ListRecords := ∀ j, (joint).Record j

/-- The sheet carried by a present port, with explicit domain. -/
abbrev listSheet (i : Port) (u : NodeState P V k)
    (hi : (TurnRead.base P V k).port v i = some u) :
    ListRecords P V hε hε' μ hμ weighted hn α v w raw z → Sheet m Z :=
  Parallel.Routing.presentTag (p := joint) (route) i u hi

local notation "sheet" => listSheet P V hε hε' μ hμ weighted hn weight α hk v w raw z vp

variable (y : ListRecords P V hε hε' μ hμ weighted hn α v w raw z)

/-- Reading one linked coordinate in the sheet gives exactly the
gated list of the routed record. This does not assume a truthful draw. -/
theorem list_access (i : Port) (u : NodeState P V k)
    (hi : (TurnRead.base P V k).port v i = some u) (j : IncomingAt m id u) :
    let r := pickPort P V k hε hε' hk vp i hi j
    sheet i u hi y j.val =
      Envelope.emit (common_le (distances P V m v) (level P V v) r.val)
        (Nat.le_of_lt_succ r.val.2.2.isLt) (port_depth_le i r.val)
        ((sched v w).portGate v r.val i)
        (Envelope.portMarks ((plant).sites v w |>.order r) (y r) i) := by
  intro r
  let f := fun j : IncomingAt m id u =>
    ((route).store i u hi j).tag (y ((route).role i u hi j)) i
  exact (format_at P V m k u f j).trans ((plant).reserved_tag trees v w
    (fun t => anchorCut P V μ hμ weighted v t.val) z r
    ((sched v w).portGate v r.val) (y r) i)

local notation "access" => list_access P V hε hε' μ hμ weighted hn weight α hk

theorem list_none_iff (i : Port) (u : NodeState P V k)
    (hi : (TurnRead.base P V k).port v i = some u) (j : IncomingAt m id u) :
    let r := pickPort P V k hε hε' hk vp i hi j
    sheet i u hi y j.val = none ↔
      (sched v w).portGate v r.val i = false := by
  rw [access v w raw z vp y i u hi j]
  exact Envelope.emit_none_iff

theorem list_present_iff (i : Port) (u : NodeState P V k)
    (hi : (TurnRead.base P V k).port v i = some u) (j : IncomingAt m id u) :
    let r := pickPort P V k hε hε' hk vp i hi j
    sheet i u hi y j.val ≠ none ↔
      (sched v w).portGate v r.val i = true := by
  simp only [ne_eq,list_none_iff P V hε hε' μ hμ weighted hn weight α hk v w raw z vp y
    i u hi j,Bool.not_eq_false]

variable (v' : Choice P V k) (w' : Key n m M)
    (z' : (watch P V hε hε' μ hμ weighted hn α v' w').Transcript)
    (vp' : Picked P V k hε hε' v')
    (y' : ListRecords P V hε hε' μ hμ weighted hn α v' w' raw z')
    (b : Bool) (hi : (TurnRead.base P V k).port v' (Wire.side b) = some (src v))

local notation "upSheet" => listSheet P V hε hε' μ hμ weighted hn weight α hk v' w' raw z' vp'
local notation "upRole" => pickPort P V k hε hε' hk vp' (Wire.side b) hi
local notation "inRole" => pickPort P V k hε hε' hk vp Port.source (u := src v) rfl

/-- On an arbitrary common sheet, the parent's child array and the
child's reordered source array have the same gate. When the gate is
open, all three list parameters and both marks of every entry agree. -/
theorem list_matched
    (he : upSheet (Wire.side b) (src v) hi y' =
    sheet .source (src v) rfl y)
    (j : IncomingAt m id (src v)) :
    let r := upRole j
    let s := inRole j
    Envelope.Matched ((sched v' w').portGate v' r.val (Wire.side b))
      ((sched v w).portGate v s.val .source)
      (fun t : Child (q (distances P V m v') (level P V v') r.val)
          r.val.1.val r.val.2.2.val b => (y' r).children ⟨b,t⟩)
      ((y s).source ∘ ((plant).sites v w |>.order s).symm) := by
  have ha := access v' w' raw z' vp' y' (Wire.side b) (src v) hi j
  have hb := access v w raw z vp y .source (src v) rfl j
  have hm := Envelope.matched (ha.symm.trans ((congrFun he j.val).trans hb))
  cases b <;> exact hm

end
end IntervalSums.TurnRead.Physical
