/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffRenewal
public import IntervalSums.GramPayoffTelescope
public import IntervalSums.GramPayoffBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replacing all proxy band differences with sampled terminal scores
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
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "G₀" => TurnRead.base P V k

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)] [Fintype S] [Fintype W]
    (s : Legal (TurnRead.base P V k) → ℝ)
    {ρ : NodeState P V k × (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z) → ℝ}

variable (F₀ : (Ports.system (TurnRead.base P V k)
      (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)).Feasible ρ
    (signedTuples (T := PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
      s (fun ω => ((packetAssignment (k := k) (m := m) (M := M)
        P V μ hμ weighted hn weight α hk probe).edges.feasible ω).law)))

local notation "curveOf" => packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := W)

/-- The witness predicate is defined before installing a finite enumeration
of legal trees. Tuple counts agree for the two equality decisions. -/
private theorem count_pos_transfer {U : Type} {a b : DecidableEq U} {T : Flow.Tree U} {t : U}
    (h : 0 < @Flow.Tree.count U a T t) : 0 < @Flow.Tree.count U b T t := by
  cases Subsingleton.elim a b
  exact h

theorem packet_derivation (i : F₀.law.Ω) (hi : 0 < F₀.law.weight i) :
    VerifierTree (P := P) (V := V) (m := m) (M := M) (k := k) weight hk probe (F₀.law.draw i) :=
  ⟨F₀.supports i hi, fun t ht =>
    packet_witness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀ i hi t
      (count_pos_transfer ht)⟩

theorem packet_replacement :
    |(F₀).law.avg (Tree.total (exitScore weight)) -
        (F₀).law.avg (Tree.accumulate (startScore weight))| ≤
      (F₀).law.avg (Tree.total (fun t : fullTuple => t.2.2.2.2.budget weight)) := by
  have hc := packet_renewal (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀ curveOf (payChildren weight curveOf)
  rw [← Law.avg_sub]
  refine Eq.trans_le (congrArg abs (Law.avg_congr _ ?_)) hc
  intro i hi
  have H := packet_derivation (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe s F₀ i hi
  exact H.list_telescope.symm

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
