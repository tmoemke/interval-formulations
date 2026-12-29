/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRenewal
public import IntervalSums.GramPacketPrice
public import IntervalSums.PacketIncidenceMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling from local balances on legal derivations

Check the initial score identity separately on each legal tree and then
average with signed coefficients. The local error and cancellation bounds
use the nonnegative enlarged flow. The shift tests of this flow pay for
the expected incidence budget.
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

theorem packet_incidence (hk : Full.cap m ≤ k) (budget : L.T → ℝ)
    (hb : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
      x.total budget ≤ (bill) x) :
    (F₀).law.avg (Flow.Tree.total budget) ≤ 2592 / (2:ℝ)^m * IntervalSums.mass w := by
  have hr := projective L.edges ho h
  have hs (z : Z) := hr.shifts h hk (P.addr z).cut (level₀ z)
    (Nat.le_succ_of_le ((Scale.levels P V).height_le _))
  refine le_trans ?_ (mean_incidence (F₀).law w (r₀) level₀ (F₀).normal hs)
  exact (F₀).law.avg_mono fun i hi => hb _ ((F₀).supports i hi) (witnessed L.edges ho h i hi)

theorem packet_score (hk : Full.cap m ≤ k)
    (proxy : Legal (base P V k) → ℝ) (score budget : L.T → ℝ) (target : Flow.Tree L.T → ℝ)
    (truth : ∀ ω, ∑ v, (L.draws v).test ω score = proxy ω)
    (replace : |(F₀).law.avg (Flow.Tree.total score) - (F₀).law.avg target| ≤
      (F₀).law.avg (Flow.Tree.total budget))
    (hb : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
      x.total budget ≤ (bill) x) :
    |eval s proxy - (F₀).law.avg target| ≤ 2592 / (2:ℝ)^m * IntervalSums.mass w := by
  have he := Enlarged.score L.edges ho h score
  rw [funext truth] at he
  rw [← he]
  exact replace.trans (packet_incidence h w L ho hk budget hb)

end
end IntervalSums.TurnRead.Physical.Build.Closed
