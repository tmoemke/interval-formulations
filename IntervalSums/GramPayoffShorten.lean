/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketShorten
public import IntervalSums.GramPayoffDiscard
public import IntervalSums.GramPayoffInitial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cost of shortening a packet list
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
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)
local notation "sourceAt" => packetStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := D)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype D]

local notation "planAt" => (packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe)
local notation "jointAt" => (fun ω => ((planAt).edges.feasible ω).law)

variable (c : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
    (r : Reserved (distances P V m c.1) (level P V c.1))

open Flow.Sample

local notation "keyAt" => fun t : savedTuple => t.2.2.2.2.location
local notation "res" => q (distances P V m c.1) (level P V c.1) r.val
local notation "depthAt" => r.val.1.val
local notation "bandAt" => r.val.2.2.val
local notation "recordAt" => Draw.PairMarked (Option Z) res bandAt

local notation "arrayAt" => fun x : Flow.Tree savedTuple => sourceAt c r x.top


variable {U : Type} [Fintype U] [DecidableEq U]
    {H : Flow.System U (Ports.Tuple (Choice P V k)
      (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α D))} {ρ : U → ℝ}
    (p : Legal (TurnRead.base P V k) → ℝ)

local notation "table" => signedTuples (T := savedTuple) p jointAt

variable {G : Type} [Fintype G] [Nonempty G] {A₀ W : ℝ} {N : ℕ}

local notation "gapAt" => Lengths.shortenGap res depthAt bandAt
local notation "costAt" => Lengths.shortenCost res depthAt bandAt
local notation "dist" => continued (T := savedTuple) p jointAt keyAt c

theorem packet_shorten_vectors (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hN : ∀ z : Fin (Lengths.shortenSample res depthAt bandAt) → recordAt, (Flow.Sample.vectors F z).card ≤ N)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W F arrayAt choose) (costAt W A₀ N) :=
  Lengths.shorten_vectors (packet_discard (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk
    probe c r p h) (Lengths.copied hr bandAt) F hA hF hW hN choose

theorem packet_shorten (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W F arrayAt choose)
      (costAt W A₀ (Fintype.card G)) := by
  apply packet_shorten_vectors (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
    c r p h hr F hA hF _ hW choose
  exact fun _ => Finset.card_image_le.trans_eq (Finset.card_univ)

local notation "rangeAt" => res / 2^depthAt
local notation "sizeAt" => Lengths.shortenSample res depthAt bandAt
local notation "amp" => 2 * (2:ℝ)^bandAt / res
local notation "countAt" => (sizeAt + rangeAt - 1).choose (rangeAt - 1)


theorem packet_shorten_monotone {B : Type} [LinearOrder B]
    (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hF : ∀ g x, |F g x| ≤ amp)
    (pos : recordAt → B) (label : G → recordAt → Fin rangeAt)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g k x, label g x = label k x → F g x = F k x)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    Flow.Sample.Observation (dist h) (gapAt W F arrayAt choose)
        (costAt W amp countAt) ∧
      costAt W amp countAt ≤ Lengths.charge res depthAt bandAt W := by
  have hm : 0 < rangeAt :=
    Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) r.property.1) (Nat.two_pow_pos _)
  have hc := Lengths.shortenCost_charge (N := countAt) hr bandAt le_rfl hW
  refine ⟨?_,hc⟩
  apply packet_shorten_vectors (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
    c r p h hr F (by positivity) hF _ hW choose
  simpa only [Fintype.card_fin] using
    Flow.Sample.monotone_vectors (I := Fin sizeAt) hm pos label hmono heval

theorem packet_shorten_bound (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hA : 0 ≤ A₀) (hF : ∀ g x, |F g x| ≤ A₀)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    (dist h).avg (fun x => |gapAt W F arrayAt choose x|) ≤ costAt W A₀ (Fintype.card G) :=
  continued_observation (T := savedTuple) p jointAt keyAt c h
    (packet_shorten (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe c r p h
      hr F hA hF hW choose)
    (Lengths.shortenCost_nonneg _ _ _ hW hA _)

theorem packet_shorten_charge {B : Type} [LinearOrder B]
    (h : H.Feasible ρ table)
    (hr : depthAt < common (distances P V m c.1) (level P V c.1) r.val)
    (F : G → recordAt → ℝ) (hF : ∀ g x, |F g x| ≤ amp)
    (pos : recordAt → B) (label : G → recordAt → Fin rangeAt)
    (hmono : ∀ g x y, pos x ≤ pos y → label g x ≤ label g y)
    (heval : ∀ g k x, label g x = label k x → F g x = F k x)
    (hW : 0 ≤ W) (choose : Flow.Tree savedTuple → G) :
    (dist h).avg (fun x => |gapAt W F arrayAt choose x|) ≤ Lengths.charge res depthAt bandAt W := by
  obtain ⟨ho,hc⟩ := packet_shorten_monotone (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk
    probe c r p h hr F hF pos label hmono heval hW choose
  exact (continued_observation (T := savedTuple) p jointAt keyAt c h ho
    (Lengths.shortenCost_nonneg _ _ _ hW (by positivity) _)).trans hc

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
