/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# All list marginals for the installed catalogue
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k) (v : Choice P V k) (w : Key n m M)
local notation "sched" => localSchedule P V μ hμ weighted hn weight
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "edgeOf" => listEdge P V μ hμ weighted hn weight α

variable (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k v)
local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "boundAt" => anchorCut P V μ hμ weighted

abbrev pairDraw :=
  (plant).reservedDraw trees v w (fun j => boundAt v j.val) z

abbrev sideLaw (j : Reserved (distances P V m v) (level P V v)) :=
  (sched v w).portμ v j.val

abbrev valueLaw (j : Reserved (distances P V m v) (level P V v)) :=
  (sched v w).portν v j.val

local notation "joint" => pairDraw P V μ hμ weighted hn α v w z
local notation "sides" => sideLaw P V μ hμ weighted hn weight v w
local notation "valuesAt" => valueLaw P V μ hμ weighted hn weight v w

include vp in
theorem sideLaw_normal (j : Reserved (distances P V m v) (level P V v)) :
    (sides j).Normal :=
  (sched v w).portμ_normal v j.val (picked_occurs P V k vp)

theorem valueLaw_normal (j : Reserved (distances P V m v) (level P V v)) (a : Bool) :
    (valuesAt j a).Normal :=
  (sched v w).portν_normal v j.val a

def listRouting :
    (joint).Routing (TurnRead.base P V k) v (format P V m k) where
  role i _ hi := pickPort P V k hk vp i hi
  store i _ hi j :=
    let r := pickPort P V k hk vp i hi j
    (plant).reservedStore trees v w (fun t => boundAt v t.val) z r
      ((sched v w).portGate v r.val)

local notation "route" => listRouting P V μ hμ weighted hn weight α hk v w z vp

theorem list_report (ω : Legal (TurnRead.base P V k)) (hv : 0 < (trees ω).count v)
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω) :
    ∀ i u (hi : (TurnRead.base P V k).port v i = some u) (j : IncomingAt m id u)
      (f : Envelope m (Option Z) → ℝ),
      let a := (route).role i u hi j
      (((route).store i u hi j).report (sides a) (valuesAt a) ((joint).code ω a) i).avg f =
        (edgeOf ω w.2 u j).avg f := by
  intro i u hi a f
  let r := pickPort P V k hk vp i hi a
  exact ((plant).port_report trees v w (fun t => boundAt v t.val) z ω r
    (sched v w) (picked_occurs P V k vp) i hi a.property.1 f).trans
    (portList_avg P V μ hμ weighted hn weight α hk v w vp ω hv hw i u hi a f)

theorem list_matches (ω : Legal (TurnRead.base P V k)) (hv : 0 < (trees ω).count v)
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω) :
    (route).Matches sides valuesAt ω (edgeOf ω w.2) := by
  intro i u hi j x
  exact list_report P V μ hμ weighted hn weight α hk v w z vp ω hv hw i u hi j _

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
