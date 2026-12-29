/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ListAccess
public import IntervalSums.GramBuildRouting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the records at each list port
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [Fintype Z]
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k) (v : Choice P V k) (w : Key n m M)
    (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k v)

local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "sched" => localSchedule P V μ hμ weighted hn weight
local notation "joint" => pairDraw P V μ hμ weighted hn α v w z
local notation "route" => listRouting P V μ hμ weighted hn weight α hk v w z vp
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)

abbrev ListRecords := ∀ j, (joint).Record j

/-- The sheet carried by a present port, with explicit domain. -/
abbrev listSheet (i : Port) (u : NodeState P V k)
    (hi : (TurnRead.base P V k).port v i = some u) :
    ListRecords P V μ hμ weighted hn α v w z → Sheet m Z :=
  Parallel.Routing.presentTag (p := joint) (route) i u hi

local notation "sheet" => listSheet P V μ hμ weighted hn weight α hk v w z vp

variable (y : ListRecords P V μ hμ weighted hn α v w z)

/-- Reading one linked coordinate in the sheet gives exactly the
gated list of the routed record. This does not assume a truthful draw. -/
theorem list_access (i : Port) (u : NodeState P V k)
    (hi : (TurnRead.base P V k).port v i = some u) (j : IncomingAt m id u) :
    let r := pickPort P V k hk vp i hi j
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

local notation "access" => list_access P V μ hμ weighted hn weight α hk

theorem list_none_iff (i : Port) (u : NodeState P V k)
    (hi : (TurnRead.base P V k).port v i = some u) (j : IncomingAt m id u) :
    let r := pickPort P V k hk vp i hi j
    sheet i u hi y j.val = none ↔
      (sched v w).portGate v r.val i = false := by
  rw [access v w z vp y i u hi j]
  exact Envelope.emit_none_iff

theorem list_present_iff (i : Port) (u : NodeState P V k)
    (hi : (TurnRead.base P V k).port v i = some u) (j : IncomingAt m id u) :
    let r := pickPort P V k hk vp i hi j
    sheet i u hi y j.val ≠ none ↔
      (sched v w).portGate v r.val i = true := by
  simp only [ne_eq,list_none_iff P V μ hμ weighted hn weight α hk v w z vp y
    i u hi j,Bool.not_eq_false]

variable (v' : Choice P V k) (w' : Key n m M)
    (z' : (watch P V μ hμ weighted hn α v' w').Transcript)
    (vp' : Picked P V k v')
    (y' : ListRecords P V μ hμ weighted hn α v' w' z')
    (b : Bool) (hi : (TurnRead.base P V k).port v' (Wire.side b) = some (src v))

local notation "upSheet" => listSheet P V μ hμ weighted hn weight α hk v' w' z' vp'
local notation "upRole" => pickPort P V k hk vp' (Wire.side b) hi
local notation "inRole" => pickPort P V k hk vp Port.source (u := src v) rfl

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
  have ha := access v' w' z' vp' y' (Wire.side b) (src v) hi j
  have hb := access v w z vp y .source (src v) rfl j
  have hm := Envelope.matched (ha.symm.trans ((congrFun he j.val).trans hb))
  cases b <;> exact hm

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
