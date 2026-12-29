/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffScoreBound
public import IntervalSums.GramBuildExperiment
public import IntervalSums.PacketIncidenceMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling error on arbitrary legal inputs

Projective shift inequalities control the expected incidence budget of
the same feasible law used for renewal and cancellation.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

noncomputable section

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

/-- Opening a plan with the ambient finite enumerations preserves its
whole law, including the signed tuple counts used to generate it. -/
private theorem unpack_law
    {n k m M r e : ℕ} {S A I Z C U T J : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [fu : Fintype U] [du : DecidableEq U] [ft : Fintype T] [dt : DecidableEq T]
    {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ} {G : System U T}
    {q : Projection G (base P V k)} {L : Layout n m M r e (Legal (base P V k)) J}
    {D : Choice P V k → L.Choices T}
    (E : Layout.Edges q (fun ω : Legal (base P V k) => ω.val) D)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => L.records ω j))
    (h : Admissible P V m B s)
    (fu' : Fintype U) (du' : DecidableEq U) (ft' : Fintype T) (dt' : DecidableEq T) :
    @System.Feasible.law U T G du' fu' ft' _ _
      (@Enlarged.feasible n k m M r e S A I Z C U T J _ P ε V _ _ _ fu' du' ft' dt'
        B s G q L D E ho h) =
    @System.Feasible.law U T G du fu ft _ _
      (@Enlarged.feasible n k m M r e S A I Z C U T J _ P ε V _ _ _ fu du ft dt
        B s G q L D E ho h) := by
  cases Subsingleton.elim fu fu'
  cases Subsingleton.elim du du'
  cases Subsingleton.elim ft ft'
  cases Subsingleton.elim dt dt'
  rfl

variable {n k m M : ℕ} {S A I Z W C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}
    [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype Z] [Fintype W]
    {B : C → Test (Choice P V k)} {s : Legal (TurnRead.base P V k) → ℝ}
    (h : Admissible P V m B s)
    (weight : Z → ℝ) (α : I → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ mode hn α v w z W)

local notation "trees" => fun ω : Legal (TurnRead.base P V k) => ω.val
local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ mode hn α)
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ mode hn α W
local notation "e₀" => experiment (k := k) (m := m) (M := M) P V μ hμ mode hn weight α hk probe
local notation "plan" => (e₀).plan

variable (ho : ∀ j, Observable (measurements P V B) (fun ω =>
    ((installed (k := k) (m := m) (M := M) P V μ hμ mode hn α).catalogue.layout
      (fun x : Legal (TurnRead.base P V k) => x.val)).records ω j))

local notation "F₀" => feasible (plan).edges ho h

local notation "drawsAt" => packetAssignment (k := k) (m := m) (M := M)
  P V μ hμ mode hn weight α hk probe
local notation "F₁" => feasible (drawsAt).edges ho h

private theorem packet_law : (F₀).law = (F₁).law :=
  unpack_law (drawsAt).edges ho h (plan).states (plan).eqU (plan).labels (plan).eqT

theorem packet_supports :
    (F₀).law.Supports (VerifierTree (P := P) (V := V) (m := m) (M := M) (k := k)
      weight hk probe) := by
  rw [packet_law (M := M) h weight α hk probe ho]
  exact packet_derivation (m := m) (M := M) (k := k) P V μ hμ mode hn weight α hk probe s (F₁)

theorem packet_score_estimate :
    |(F₀).law.avg (Flow.Tree.total (packetScore weight)) -
        (F₀).law.avg (sampledValue weight)| ≤
      2592 / (2:ℝ)^m * IntervalSums.mass weight := by
  rw [packet_law (M := M) h weight α hk probe ho]
  refine le_trans (packet_score_bound (m := m) (M := M) (k := k)
    P V μ hμ mode hn weight α hk probe s (F₁)) ?_
  let r := fun (z : Z) (x : Flow.Tree fullTuple) => rank (x.map Prod.fst) (P.addr z).cut
  let ℓ := RankData.level P (Scale.levels P V)
  have hc : Full.cap m ≤ k := (Nat.le_add_left _ _).trans hk
  have hr := projective (drawsAt).edges ho h
  have hs (z : Z) := hr.shifts h hc (P.addr z).cut (ℓ z)
    (Nat.le_succ_of_le ((Scale.levels P V).height_le _))
  refine le_trans ?_ (mean_incidence (F₁).law weight r ℓ (F₁).normal hs)
  exact (F₁).law.avg_mono fun i hi =>
    (packet_derivation (m := m) (M := M) (k := k)
      P V μ hμ mode hn weight α hk probe s (F₁) i hi).budget_le

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
