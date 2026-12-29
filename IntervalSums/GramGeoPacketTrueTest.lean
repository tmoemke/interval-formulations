/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffListPlanFixed
public import IntervalSums.PacketTrueTest
public import IntervalSums.GramGeoPacketTrueLocal
public import IntervalSums.GramGeoPacketTruthful

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replacing terminal lists by their complete address distributions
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
local notation "witness" => PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe


variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype W]

local notation "planAt" => packetAssignment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe

omit [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype W] in
private theorem average_factor {D : Type} (L : Law D) (a : ℝ) (f : D → ℝ) :
    L.avg (fun x => a * f x) = a * L.avg f := by
  simp only [Law.avg,Finset.mul_sum,mul_left_comm a]

omit [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype W] in
private theorem average_sum_congr {D U : Type} [Fintype U] (L : Law D) {f g : D → U → ℝ}
    (h : ∀ a, L.avg (fun x => f x a) = L.avg (fun x => g x a)) :
    L.avg (fun x => ∑ a, f x a) = L.avg (fun x => ∑ a, g x a) := by
  rw [Law.avg_sum, Law.avg_sum]
  exact Finset.sum_congr rfl fun a _ => h a

set_option maxHeartbeats 650000 in
omit [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype W] in
theorem true_test (v : Choice P V k) (b : PhysicalSeeds m M)
    (j : (cat).Key v b) (ω : Legal (TurnRead.base P V k)) :
    ((cat).annotated trees G₀ runs v b j).choices.test ω (exitScore weight) =
      ((cat).annotated trees G₀ runs v b j).choices.test ω (trueExit ω weight) := by
  by_cases vp : Picked P V k v
  · unfold CatalogueData.annotated listRun runAt
    rw [dif_pos vp,Parallel.Routing.sample_test,Parallel.Routing.sample_test]
    let w : Key n m M := (j.1,b)
    let d := pairDraw P V μ hμ weighted hn α v w j.2
    let l := sideLaw P V μ hμ weighted hn weight v w
    let r := valueLaw P V μ hμ weighted hn weight v w
    have hl := sideLaw_normal P V μ hμ weighted hn weight v w vp
    have hr := valueLaw_normal P V μ hμ weighted hn weight v w
    have hL := Law.together_normal (d.draws l r) (d.draws_normal l r hl hr)
    refine congrArg (((cat).atKey trees v b j).mass ω * ·) ?_
    unfold exitScore trueExit
    dsimp only [Parallel.Routing.reportTuple,Ports.annotate,Parallel.Routing.encode,
      saveProbe,savePacket,Ports.make,Packet.sourcePay,Packet.truePay,Packet.schedule,
      Packet.context,Packet.truthfulCode,Packet.location,Packet.total,Packet.exitCurve,
      Packet.More,Packet.resolution,Packet.Inputs,Packet.Roles]
    refine average_sum_congr _ (fun a => ?_)
    by_cases h : (src v).2 ≠ none ∧ ¬(0 < level P V v ∧
        a.val.1.val < common (distances P V m v) (level P V v) a.val)
    · simp only [if_pos h]
      rw [average_factor]
      let f := bandScore (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α ⟨v,b,j⟩ a
        (Target.constant n (Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2)
          a.property.1) (Nat.two_pow_pos _)))
      have ec := true_source_average P V μ hμ weighted hn weight α v w j.2 vp ω a f
      let g := localSchedule P V μ hμ weighted hn weight v w
      exact (congrArg (g.total (src v) a.val * ·) ec).trans (Law.avg_const _ hL _).symm
    · simp only [if_neg h]
  · have hm : ((cat).atKey trees v b j).mass ω = 0 := by
      rw [CatalogueData.at_mass,if_neg (fun h => vp ⟨ω,h.1⟩)]
    have he : ((cat).annotated trees G₀ runs v b j).view.mass ω = 0 := by
      change (runs v b j).view.mass ω = 0
      rw [views,hm]
    rw [Layout.Experiment.absent _ ω he,Layout.Experiment.absent _ ω he]

theorem true_exit_avg (ω : Legal (TurnRead.base P V k)) :
    (((planAt).edges.feasible ω).law).avg (Tree.total (exitScore weight)) =
      (((planAt).edges.feasible ω).law).avg (Tree.total (trueExit ω weight)) := by
  have hl := listPlan_total (k := k) (m := m) (M := M)
    P V μ hμ weighted hn weight α hk lifted
  refine (hl (exitScore weight) ω).trans (Eq.trans ?_ (hl (trueExit ω weight) ω).symm)
  refine Finset.sum_congr rfl fun v _ => Law.avg_congr _ fun j _ => ?_
  exact true_test (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe v _ _ ω

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
