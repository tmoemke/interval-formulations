/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PortList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous list routing for the installed catalogue

The injections depend on the tuple and turn memory. The law of each
reported list is the state law for every sample of nonzero mass.
The proof covers every port of one experiment at once.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k) (v : Choice P V k) (w : Key n m M)
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight
local notation "marks" => reservedCode P V hε hε' μ hμ weighted hn α
local notation "trees" => pick P V k hε hε'
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α

variable (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k hε hε' v)
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw
local notation "boundAt" => anchorCut P V μ hμ weighted

abbrev pairDraw :=
  (plant).reservedDraw trees v w (fun j => boundAt v j.val) z

abbrev sideLaw (j : Reserved (distances P V m v) (level P V v)) :=
  (sched v w).portμ v j.val

abbrev valueLaw (j : Reserved (distances P V m v) (level P V v)) :=
  (sched v w).portν v j.val

local notation "joint" => pairDraw P V hε hε' μ hμ weighted hn α v w raw z
local notation "sides" => sideLaw P V hε hε' μ hμ weighted hn weight v w
local notation "valuesAt" => valueLaw P V hε hε' μ hμ weighted hn weight v w

include vp in
theorem sideLaw_normal (j : Reserved (distances P V m v) (level P V v)) :
    (sides j).Normal :=
  (sched v w).portμ_normal v j.val (picked_occurs P V k hε hε' vp)

theorem valueLaw_normal (j : Reserved (distances P V m v) (level P V v)) (a : Bool) :
    (valuesAt j a).Normal :=
  (sched v w).portν_normal v j.val a

def listRouting :
    (joint).Routing (TurnRead.base P V k) v (format P V m k) where
  role i _ hi := pickPort P V k hε hε' hk vp i hi
  store i _ hi j :=
    let r := pickPort P V k hε hε' hk vp i hi j
    (plant).reservedStore trees v w (fun t => boundAt v t.val) z r
      ((sched v w).portGate v r.val)

local notation "route" => listRouting P V hε hε' μ hμ weighted hn weight α hk v w raw z vp

theorem list_report (ω : Samples P V) (hv : 0 < (trees ω).count v)
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω) :
    ∀ i u (hi : (TurnRead.base P V k).port v i = some u) (j : IncomingAt m id u)
      (f : Envelope m (Option Z) → ℝ),
      let a := (route).role i u hi j
      (((route).store i u hi j).report (sides a) (valuesAt a) ((joint).code ω a) i).avg f =
        (edgeOf ω w.2 u j).avg f := by
  intro i u hi a f
  let r := pickPort P V k hε hε' hk vp i hi a
  exact ((plant).port_report trees v w (fun t => boundAt v t.val) z ω r
    (sched v w) (picked_occurs P V k hε hε' vp) i hi a.property.1 f).trans
    (portList_avg P V hε hε' μ hμ weighted hn weight α hk v w vp ω hv hw i u hi a f)

theorem list_matches (ω : Samples P V) (hv : 0 < (trees ω).count v)
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω) :
    (route).Matches sides valuesAt ω (edgeOf ω w.2) := by
  intro i u hi j x
  exact list_report P V hε hε' μ hμ weighted hn weight α hk v w raw z vp ω hv hw i u hi j _

end
end IntervalSums.TurnRead.Physical
