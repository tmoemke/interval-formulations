/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTrueAverage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The local exit payment agrees with its population mean

All other draws and the answers saved by a probe may depend on the
slot being priced. The price itself depends only on that slot and
the location of the packet.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "views" => listRun_view P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "realAt" => listRun_realize P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "route" => listRouting P V hε hε' μ hμ weighted hn weight α hk
local notation "witness" => PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe


variable (v : Choice P V k) (w : Key n m M)
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k hε hε' v) (ω : Samples P V)
    (j : Reserved (distances P V m v) (level P V v))

local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight v w
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw
local notation "joint" => pairDraw P V hε hε' μ hμ weighted hn α v w raw z
local notation "loc" => packetKey P V hε hε' μ hμ weighted hn α raw v w z
set_option quotPrecheck false
local notation "sizeAt" => q (distances P V m v) (level P V v) j.val
local notation "recordAt" => Draw.PairMarked (Option Z) sizeAt j.val.2.2.val
local notation "inputs" => Lengths.Chosen sizeAt j.val.1.val j.val.2.2.val ⊕
  Lengths.Fresh sizeAt j.val.1.val j.val.2.2.val
local notation "sides" => sideLaw P V hε hε' μ hμ weighted hn weight v w
local notation "valuesAt" => valueLaw P V hε hε' μ hμ weighted hn weight v w
local notation "allDraw" => Law.together ((joint).draws sides valuesAt)
local notation "marks" => reservedCode P V hε hε' μ hμ weighted hn α v w j ω

set_option quotPrecheck true
include vp in
theorem true_source_average (f : recordAt → ℝ) :
    (allDraw).avg (fun y => (Law.uniform (inputs)).avg
      (fun i => f (((joint).truth ω y j).source i))) =
      (((sched).address (src v) j.val).map marks).avg f := by
  letI : Nonempty ((joint).I j ⊕ (joint).C j) :=
    ⟨((joint).order j).symm ⟨0,Lengths.positive j.property.1 _⟩⟩
  have he := Parallel.source_average (joint) sides valuesAt
    (sideLaw_normal P V hε hε' μ hμ weighted hn weight v w vp)
    (valueLaw_normal P V hε hε' μ hμ weighted hn weight v w) ω j f
  refine he.trans ?_
  have hc : (joint).code ω j = marks :=
    (plant).reserved_code trees v w (fun t => anchorCut P V μ hμ weighted v t.val) z ω j
  rw [hc,Law.map_avg,Law.map_avg]
  exact (sched).port_bind_avg v j.val (picked_occurs P V k hε hε' vp) _

end
end IntervalSums.TurnRead.Physical
