/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ProbeStart
public import IntervalSums.GramPayoffListPlanFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The first list in a saved local experiment
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)
    [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)
    (v : Choice P V k) (w : Key n m M)
    (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k v)
    (j : Reserved (distances P V m v) (level P V v))

local notation "sched" => localSchedule P V μ hμ weighted hn weight v w
local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "cat" => Installation.catalogue (plant)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "joint" => pairDraw P V μ hμ weighted hn α v w z
local notation "loc" => packetKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z
local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "lifted" => saveProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe
local notation "sizeAt" => q (distances P V m v) (level P V v) j.val

def forecastCode : Option Z → Draw.PairMarked (Option Z) sizeAt j.val.2.2.val :=
  Draw.pairCode
    (grid_at (Function.Embedding.refl _) _ _ _ j.property false)
    (grid_at (Function.Embedding.refl _) _ _ _ j.property true)
    (forecast P V μ hμ weighted hn α v w z j.val false)
    (forecast P V μ hμ weighted hn α v w z j.val true)
    (anchorCut P V μ hμ weighted v j.val false)
    (anchorCut P V μ hμ weighted v j.val true)

local notation "marks" => forecastCode P V μ hμ weighted hn α v w z j

omit [Fintype Z] in
@[simp] theorem forecastCode_fst (a : Option Z) : (marks a).1 = a := rfl

def startLaw :=
  (((sched).address (src v) j.val).map marks).iid
    (Fin (slots sizeAt j.val.1.val j.val.2.2.val))

local notation "lawAt" => startLaw P V μ hμ weighted hn weight α v w z j

theorem startLaw_normal : (lawAt).Normal :=
  Law.iid_normal _ (show (((sched).address (src v) j.val).map marks).Normal from
    ((sched).group (src v) j.val).law_normal _ _)

/-- The first list in canonical slot order. The fallback can only
be used away from this location. -/
def readStart (a : saved) :
    Fin (slots sizeAt j.val.1.val j.val.2.2.val) → Draw.PairMarked (Option Z) sizeAt j.val.2.2.val :=
  match a.read loc with
  | none => fun _ => marks none
  | some p => (p.2.1 j).source ∘ (Lengths.order sizeAt j.val.1.val j.val.2.2.val).symm

local notation "readAt" => readStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z j
local notation "makePacket" => savePacket (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z

omit [Fintype Z] in
theorem readStart_save (y : (joint).All) (r : ∀ i, (joint).Record i) (a : W) :
    readAt (makePacket y r a) =
      (r j).source ∘ (Lengths.order sizeAt j.val.1.val j.val.2.2.val).symm := by
  rw [readStart,savePacket_read]

omit [Fintype Z] in
theorem saveProbe_start (y : (joint).All) (r : ∀ i, (joint).Record i) (a : (probe v w z).A) :
    readAt ((lifted v w z).save y r a) = (r j).source ∘ ((joint).order j).symm :=
  readStart_save (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z j y r ((probe v w z).save y r a)

variable (live : (localSchedule P V μ hμ weighted hn weight v w).live (src v) j.val) (hj : j.val.1.val = 0)
local notation "sides" => sideLaw P V μ hμ weighted hn weight v w
local notation "valuesAt" => valueLaw P V μ hμ weighted hn weight v w

include hk vp live hj in
theorem startLaw_avg (ω : Legal (TurnRead.base P V k)) (hz : ((cat).view trees v w z).mass ω ≠ 0)
    (f : (joint).Ordered j → ℝ) :
    ((((sides j).bind (valuesAt j)).map ((joint).code ω j)).iid
      (Fin (slots sizeAt j.val.1.val j.val.2.2.val))).avg f = (lawAt).avg f := by
  have he : (joint).code ω j = marks :=
    ((plant).reserved_code trees v w (fun t => anchorCut P V μ hμ weighted v t.val) z ω j).trans
      (reservedCode_start P V μ hμ weighted hn v w ω hk weight α z hz j live hj)
  rw [he]
  exact (sched).port_incoming v j.val (picked_occurs P V k vp) marks f

local notation "grammarAt" => TurnRead.base P V k
local notation "runs" => listRun (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk lifted
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)

abbrev packetStart (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1)) (t : savedTuple) :=
  readStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α c.1 (c.2.2.1,c.2.1) c.2.2.2 r t.2.2.2.2

abbrev packetStartLaw (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1)) :=
  startLaw P V μ hμ weighted hn weight α c.1 (c.2.2.1,c.2.1) c.2.2.2 r

local notation "sourceAt" => packetStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := W)
local notation "startAt" => packetStartLaw (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α

include vp live hj in
theorem probeStart :
    ((cat).annotated trees grammarAt runs v w.2 ⟨w.1,z⟩).choices.Fixed
      (fun t => t.2.2.2.2.location) loc (fun t => readAt t.2.2.2.2) lawAt := by
  unfold CatalogueData.annotated listRun runAt
  rw [dif_pos vp]
  let d := listRouting P V μ hμ weighted hn weight α hk v w z vp
  have hc := Parallel.Routing.sample_start (p := joint) sides valuesAt
    (sideLaw_normal P V μ hμ weighted hn weight v w vp)
    (valueLaw_normal P V μ hμ weighted hn weight v w)
    d (fun _ => none)
    (fun b i _ => (plant).other trees v w z b i) (lifted v w z)
    ((cat).portNote trees grammarAt v w.2 ⟨w.1,z⟩)
    (fun t => t.2.2.2.2.location) loc j (fun t => readAt t.2.2.2.2) lawAt
    (fun _ _ _ => rfl)
    (saveProbe_start (k := k) (m := m) (M := M) P V μ hμ weighted hn α probe v w z j)
    (startLaw_avg (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk v w z vp j live hj)
  exact hc

theorem packet_start_local (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1))
    (hl : (localSchedule P V μ hμ weighted hn weight
      c.1 (c.2.2.1,c.2.1)).live (src c.1) r.val) (hr : r.val.1.val = 0)
    (v : Choice P V k) (vp : Picked P V k v)
    (b : PhysicalSeeds m M) (a : (cat).Key v b) :
    ((cat).annotated trees grammarAt runs v b a).choices.Fixed
      (fun t => t.2.2.2.2.location) c (sourceAt c r) (startAt c r) := by
  by_cases e : (⟨v,b,a⟩ : location) = c
  · subst c
    exact probeStart (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
      v (a.1,b) a.2 vp r hl hr
  · unfold CatalogueData.annotated listRun runAt
    rw [dif_pos vp]
    let w : Key n m M := (a.1,b)
    let d := listRouting P V μ hμ weighted hn weight α hk v w a.2 vp
    have hc := d.sample_miss (fun _ => none)
      (sideLaw P V μ hμ weighted hn weight v w)
      (valueLaw P V μ hμ weighted hn weight v w)
      (sideLaw_normal P V μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V μ hμ weighted hn weight v w)
      (fun p i _ => (plant).other trees v w a.2 p i)
      (lifted v w a.2) ((cat).portNote trees grammarAt v b a)
      (fun t => t.2.2.2.2.location) c (fun _ _ _ => e) (sourceAt c r) (startAt c r)
    exact hc

theorem packet_start_fixed [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype W]
    (c : location) (r : Reserved (distances P V m c.1) (level P V c.1))
    (hl : (localSchedule P V μ hμ weighted hn weight
      c.1 (c.2.2.1,c.2.1)).live (src c.1) r.val) (hr : r.val.1.val = 0) :
    FixedLaw (T := savedTuple) (fun ω => ((packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe).edges.feasible ω).law) (fun t => t.2.2.2.2.location) c (sourceAt c r) (startAt c r) :=
  listPlan_fixed (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk lifted
    (fun t => t.2.2.2.2.location) c (sourceAt c r) (startAt c r)
    (packet_start_local (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r hl hr)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
