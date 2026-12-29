/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalScore
public import IntervalSums.GramOrdinaryMarkTransfer
public import IntervalSums.GramOrdinaryMarks
public import IntervalSums.GramLegalMarksDecode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing sampled scores under the same seed

On a single legal derivation the projected ranks are fixed, even if a
tuple can occur in several different legal trees. Only the law of the
seed and unbiasedness of the additive score are needed there. The second
comparison takes place on the enlarged flow after signed mixing.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Finset Flow Signed Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section
open Flow.System Signed.Gram Enlarged

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT
variable {n k m M : ℕ} {S A I Z C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [Fintype Z] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode}
    {hn : 0 < n} {B : C → Test (Choice P V k)}
    {s : Legal (base P V k) → ℝ} (h : Admissible P V m B s) (w : Z → ℝ)
    (L : PacketPlan (k := k) P V μ hμ mode hn m M)
    (ho : ∀ j, Observable (measurements P V B) (fun ω =>
      ((legalInstall P V μ hμ mode hn m M L.verify L.search).catalogue.layout
        (fun ω : Legal (base P V k) => ω.val)).records ω j))

local notation "F₀" => feasible L.edges ho h
local notation "r₀" => fun z : Z => fun x : Flow.Tree L.T => rank (x.map L.proj.tuple) (P.addr z).cut
local notation "level₀" => RankData.level P (Scale.levels P V)
local notation "bill" => fun x : Flow.Tree L.T =>
  ∑ z, |w z| * (8 * Shift.penalty V.H (level₀ z) (Full.cap m) ((r₀) z x) (2^m))

local notation "R₀" => projectedRanks L.proj
local notation "X₀" => legalRanks (k := k) P V
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "Ω" => Legal (base P V k)

omit [Fintype Z] in
theorem PacketPlan.truthful_score (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (value : RankData n V.H → PhysicalSeeds m M → ℝ)
    (score : L.T → ℝ) (hu : L.UniformSeed seed)
    (he : ∀ ω : Ω, (L.edges.feasible ω).law.avg
      (fun x => x.total score - value (R₀ x) (seed x)) = 0) (ω : Ω) :
    ∑ v, (L.draws v).test ω score = (fresh).avg (value (X₀ ω)) := by
  have ht := he ω
  rw [Law.avg_sub, sub_eq_zero] at ht
  rw [← L.edges.occurrence ω score, ht, ← hu ω]
  apply Law.avg_congr
  intro j hj
  have hp := L.proj.accepted ((L.edges.feasible ω).supports j hj)
  rw [projectedRanks,dif_pos hp]
  have hω : (⟨_,hp⟩ : Ω) = ω := Subtype.ext (truthful L.edges ω j hj)
  rw [hω]

def PacketPlan.Balances (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (value : RankData n V.H → PhysicalSeeds m M → ℝ) : Prop :=
  L.UniformSeed seed ∧ L.AdditiveMarks seed ∧
  ∃ score budget : L.T → ℝ,
    (∀ ω : Ω, (L.edges.feasible ω).law.avg (fun x => x.total score - value (R₀ x) (seed x)) = 0) ∧
    |(F₀).law.avg (Flow.Tree.total score) - (F₀).law.avg (fun x => value (R₀ x) (seed x))| ≤
      (F₀).law.avg (Flow.Tree.total budget) ∧
    ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x → x.total budget ≤ (bill) x

theorem PacketPlan.balanced_score (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (value : RankData n V.H → PhysicalSeeds m M → ℝ) (hk : Full.cap m ≤ k)
    (hb : PacketPlan.Balances h w L ho seed value) :
    MarkPool.Fresh (F₀).law R₀ seed (heights P V μ hμ mode) ∧
    |eval s (fun ω => (fresh).avg (value (X₀ ω))) -
      (F₀).law.avg (fun x => value (R₀ x) (seed x))| ≤ 2592 / (2:ℝ)^m * IntervalSums.mass w := by
  obtain ⟨hu,ha,score,budget,he,hr,hb'⟩ := hb
  exact ⟨L.fresh seed ho h hu ha, packet_score h w L ho hk _ score budget _
    (L.truthful_score seed value score hu he) hr hb'⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed
