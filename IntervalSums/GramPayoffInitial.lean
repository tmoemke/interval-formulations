/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketInitial
public import IntervalSums.GramPayoffProbeStart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling error at the first list of a live role
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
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
    (hk : m + Full.cap m ≤ k)

variable {D : Type}
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z D)

open Flow Signed
local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "sourceAt" => packetStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := D)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

variable (c : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
    (r : Reserved (distances P V m c.1) (level P V c.1))

local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "marks" => forecastCode P V μ hμ weighted hn α c.1 (c.2.2.1,c.2.1) c.2.2.2 r
local notation "sched" => localSchedule P V μ hμ weighted hn weight c.1 (c.2.2.1,c.2.1)
local notation "depthAt" => r.val.1.val
local notation "bandAt" => r.val.2.2.val
local notation "recordAt" => Draw.PairMarked (Option Z) res bandAt

/-- Law of one address, with both address marks computed from
the depth-zero transcript. -/
def initialAddress : Law recordAt := ((sched).address (src c.1) r.val).map marks

local notation "recordLaw" => initialAddress (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r

omit [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] in
theorem initialAddress_normal : (recordLaw).Normal :=
  ((sched).group (src c.1) r.val).law_normal _ _

local notation "arrayAt" => fun x : Flow.Tree savedTuple => sourceAt c r x.top


variable {U : Type} [Fintype U] [DecidableEq U]
    {H : Flow.System U (Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D))} {ρ : U → ℝ}
    (p : Legal (TurnRead.base P V k) → ℝ)

local notation "table" => signedTuples (T := savedTuple) p jointAt

theorem packet_start_iid (h : H.Feasible ρ table) (hp : 0 < push keyAt table c)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (f : (Fin (slots res depthAt bandAt) → recordAt) → ℝ) :
    (continued (T := savedTuple) p jointAt keyAt c h).avg (fun x => f (sourceAt c r x.top)) =
    ((recordLaw).iid (Fin (slots res depthAt bandAt))).avg f :=
  Signed.start (T := savedTuple) p jointAt keyAt c h recordLaw (sourceAt c r) hp
    (packet_start_fixed (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r live hr) f

variable {G : Type} [Fintype G] [Nonempty G] {A₀ W : ℝ} {N : ℕ}

local notation "gapAt" => Lengths.initialGap res depthAt bandAt
local notation "costAt" => Lengths.initialCost res depthAt bandAt
local notation "dist" => continued (T := savedTuple) p jointAt keyAt c
local notation "hStart" => packet_start_iid (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk
  probe c r p

theorem packet_initial_vectors (h : H.Feasible ρ table) (hp : 0 < push keyAt table c)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hN : ∀ z : Fin (slots res depthAt bandAt) → recordAt, (Flow.Sample.vectors F z).card ≤ N)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W recordLaw F arrayAt choose) (costAt W A₀ N) :=
  Lengths.observe_initial (Lengths.positive r.property.1 _)
    (initialAddress_normal (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α c r)
    arrayAt (hStart h hp live hr) hA hF hN hW choose

theorem packet_initial (h : H.Feasible ρ table) (hp : 0 < push keyAt table c)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W recordLaw F arrayAt choose)
      (costAt W A₀ (Fintype.card G)) := by
  apply packet_initial_vectors (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
    c r p h hp live hr F hA hF _ hW choose
  exact fun _ => Finset.card_image_le.trans_eq (Finset.card_univ)

local notation "rangeAt" => res / 2^depthAt
local notation "sizeAt" => slots res depthAt bandAt
local notation "amp" => 2 * (2:ℝ)^bandAt / res
local notation "countAt" => (sizeAt + rangeAt - 1).choose (rangeAt - 1)


theorem packet_initial_monotone {B : Type} [LinearOrder B]
    (h : H.Feasible ρ table) (hp : 0 < push keyAt table c)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hF : ∀ g x, |F g x| ≤ amp)
    (pos : recordAt → B) (label : G → recordAt → Fin rangeAt)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g k x, label g x = label k x → F g x = F k x)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W recordLaw F arrayAt choose)
        (costAt W amp countAt) ∧
      costAt W amp countAt ≤ Lengths.charge res depthAt bandAt W := by
  have hm : 0 < rangeAt :=
    Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) r.property.1) (Nat.two_pow_pos _)
  have hc := Lengths.initialCost_charge (q := res) (t := depthAt) (l := bandAt)
    hm le_rfl le_rfl hW
  refine ⟨?_,hc⟩
  apply packet_initial_vectors (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
    c r p h hp live hr F (by positivity) hF _ hW choose
  simpa only [Fintype.card_fin] using
    Flow.Sample.monotone_vectors (I := Fin sizeAt) hm pos label hmono heval

theorem packet_initial_bound (h : H.Feasible ρ table)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    (dist h).avg (fun x => |gapAt W recordLaw F arrayAt choose x|) ≤
      costAt W A₀ (Fintype.card G) := by
  rcases (fiber_nonneg h keyAt c).eq_or_lt with hz|hp
  · rw [continued,Law.bind_avg,fiber_avg,← hz,div_zero]
    unfold Lengths.initialCost
    positivity
  exact (packet_initial (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r p
    h hp live hr F hA hF hW choose).bound (fiber_graft_normal h keyAt c hp)

theorem packet_initial_charge {B : Type} [LinearOrder B]
    (h : H.Feasible ρ table)
    (live : (sched).live (src c.1) r.val) (hr : depthAt = 0)
    (F : G → recordAt → ℝ) (hF : ∀ g x, |F g x| ≤ amp)
    (pos : recordAt → B) (label : G → recordAt → Fin rangeAt)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g k x, label g x = label k x → F g x = F k x)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    (dist h).avg (fun x => |gapAt W recordLaw F arrayAt choose x|) ≤
      Lengths.charge res depthAt bandAt W := by
  rcases (fiber_nonneg h keyAt c).eq_or_lt with hz|hp
  · rw [continued,Law.bind_avg,fiber_avg,← hz,div_zero]
    unfold Lengths.charge
    positivity
  obtain ⟨ho,hc⟩ := packet_initial_monotone (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk
    probe c r p h hp live hr F hF pos label hmono heval hW choose
  exact (ho.bound (fiber_graft_normal h keyAt c hp)).trans hc

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
