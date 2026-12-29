/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTrueLocal
public import IntervalSums.GramGeoPacketTrueAverage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The local exit payment agrees with its population mean
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

local notation "lifted" => saveProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe
local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk (lifted)
local notation "views" => listRun_view (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk (lifted)
local notation "realAt" => listRun_realize (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk (lifted)
local notation "route" => listRouting P V μ hμ weighted hn weight α hk
local notation "witness" => PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

variable (v : Choice P V k) (w : Key n m M)
    (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k v) (ω : Legal (TurnRead.base P V k))
    (j : Reserved (distances P V m v) (level P V v))

local notation "sched" => localSchedule P V μ hμ weighted hn weight v w
local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "joint" => pairDraw P V μ hμ weighted hn α v w z
local notation "loc" => packetKey P V μ hμ weighted hn α v w z
set_option quotPrecheck false
local notation "sizeAt" => q (distances P V m v) (level P V v) j.val
local notation "recordAt" => Draw.PairMarked (Option Z) sizeAt j.val.2.2.val
local notation "inputs" => Lengths.Chosen sizeAt j.val.1.val j.val.2.2.val ⊕
  Lengths.Fresh sizeAt j.val.1.val j.val.2.2.val
local notation "sides" => sideLaw P V μ hμ weighted hn weight v w
local notation "valuesAt" => valueLaw P V μ hμ weighted hn weight v w
local notation "allDraw" => Law.together ((joint).draws sides valuesAt)
local notation "marks" => reservedCode P V μ hμ weighted hn α v w j ω

set_option quotPrecheck true
include vp in
theorem true_source_average (f : recordAt → ℝ) :
    (allDraw).avg (fun y => (Law.uniform (inputs)).avg
      (fun i => f (((joint).truth ω y j).source i))) =
      (((sched).address (src v) j.val).map marks).avg f := by
  letI : Nonempty ((joint).I j ⊕ (joint).C j) :=
    ⟨((joint).order j).symm ⟨0,Lengths.positive j.property.1 _⟩⟩
  have he := Parallel.source_average (joint) sides valuesAt
    (sideLaw_normal P V μ hμ weighted hn weight v w vp)
    (valueLaw_normal P V μ hμ weighted hn weight v w) ω j f
  refine he.trans ?_
  have hc : (joint).code ω j = marks :=
    (plant).reserved_code trees v w (fun t => anchorCut P V μ hμ weighted v t.val) z ω j
  rw [hc,Law.map_avg,Law.map_avg]
  exact (sched).port_bind_avg v j.val (picked_occurs P V k vp) _

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
