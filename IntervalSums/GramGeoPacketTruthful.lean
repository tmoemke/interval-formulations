/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffListPlanFixed
public import IntervalSums.PacketTruthful
public import IntervalSums.GramGeoPacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common witnesses for all packets on a truthful input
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

private theorem count_change {U : Type} {a b : DecidableEq U} {T : Flow.Tree U} {t : U}
    (h : 0 < @Flow.Tree.count U a T t) : 0 < @Flow.Tree.count U b T t := by
  cases Subsingleton.elim a b
  exact h

theorem truthful_witness (ω : Legal (TurnRead.base P V k))
    (i : (((planAt).edges.feasible ω).law).Ω) (hi : 0 < (((planAt).edges.feasible ω).law).weight i)
    (t : fullTuple) (hc : 0 < ((((planAt).edges.feasible ω).law).draw i).count t) :
    witness ω t := by
  let L := ((planAt).edges.feasible ω).law
  have ht : 0 < L.avg (fun x => x.count t) :=
    (mul_pos hi (count_change hc)).trans_le (Finset.single_le_sum
      (f := fun j => L.weight j * (L.draw j).count t)
      (fun j _ => mul_nonneg (L.nonneg j)
        ((L.draw j).total_nonneg (fun _ => ite_nonneg zero_le_one le_rfl))) (Finset.mem_univ i))
  unfold L at ht
  rw [(planAt).edges.counts] at ht
  obtain ⟨hv,b,j,hj,he⟩ := Enlarged.local_witness_of_mass (planAt) ω t ht
  let r := (cat).annotateAt trees G₀ runs _ ω b t.1 hv
    (listRun_realize (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk lifted ω t.1 hv b)
  exact packet_of_local (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
    ω t.1 hv b t (r.reported j hj he)

theorem truthful_verifier (ω : Legal (TurnRead.base P V k))
    (i : (((planAt).edges.feasible ω).law).Ω) (hi : 0 < (((planAt).edges.feasible ω).law).weight i) :
    VerifierTree (P := P) (V := V) (k := k) (m := m) (M := M) weight hk probe ((((planAt).edges.feasible ω).law).draw i) := by
  refine ⟨((planAt).edges.feasible ω).supports i hi,?_⟩
  intro t hc
  exact ⟨ω,truthful_witness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
    ω i hi t (count_change hc)⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
