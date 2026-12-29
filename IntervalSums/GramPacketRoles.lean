/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPacketLocal
public import IntervalSums.GramOrdinaryExperiment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying the sampling error by individual list operations

The data to check at a role are the start, shortening and copy laws.
The two keys may differ. The copy key must determine the child states,
whereas the error key may omit them. Both use the same flow.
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


local notation "lawAt" => fun ω => (L.edges.feasible ω).law
local notation "massAt" => signedTuples s (lawAt)

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    (key : L.T → D) (group : L.T → J) (child : J → Branch L.U)
    (R : D → Type) [∀ d, Fintype (R d)] (Copies : J → Type) [∀ j, Fintype (Copies j)]
    (gap : ∀ d, R d → Flow.Tree L.T → ℝ) (cost : ∀ d, R d → ℝ)
    (copy : ∀ j, Copies j → Branch (Flow.Tree L.T) → L.T → ℝ)

local notation "fee" => fun t : L.T => ∑ r, cost (key t) r
local notation "err" => fun x : Flow.Tree L.T => ∑ r, gap (key x.top) r x
local notation "rep" => fun x : Flow.Tree L.T => ∑ r, copy (group x.top) r x.branches x.top

theorem PacketPlan.balance_of_roles
    (seed : Flow.Tree L.T → PhysicalSeeds m M) (value : RankData n V.H → PhysicalSeeds m M → ℝ)
    (hu : L.UniformSeed seed) (hm : L.AdditiveMarks seed)
    (score budget incoming : L.T → ℝ) (outgoing : L.T → Bool → ℝ)
    (unbiased : ∀ ω : Ω, (lawAt ω).avg (fun x => x.total score - value (R₀ x) (seed x)) = 0)
    (ha : ∀ t, 0 < massAt t → L.system.kids t = child (group t))
    (hz : ∀ j, 0 < push group massAt j → ∀ r b, Flow.Sample.Copy (fiber F₀ group j) (copy j r b))
    (hle : ∀ d, 0 < push key massAt d → ∀ r, Flow.Sample.Observation
      ((fiber F₀ key d).bind (fun t => L.system.graft t (F₀).kernel)) (gap d r) (cost d r))
    (tel : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x → x.total score - value (R₀ x) (seed x) =
      x.accumulate (fun y => (err) y + (rep) y))
    (pos : ∀ t b, 0 ≤ outgoing t b)
    (root : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x → incoming x.top ≤ 0)
    (step : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x → ∀ t, 0 < x.count t →
      (fee) t + (outgoing t false + outgoing t true) ≤ budget t + incoming t)
    (edge : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x → ∀ t u, 0 < x.count t → 0 < x.count u →
      ∀ b, L.system.port t (Wire.side b) = L.system.port u .source → incoming u ≤ outgoing t b)
    (hb : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
      x.total budget ≤ (bill) x) :
    PacketPlan.Balances h w L ho seed value := by
  refine ⟨hu,hm,score,budget,unbiased,?_,hb⟩
  refine (F₀).replacement key group child R Copies gap cost copy score _ (Witnessed L.draws)
    budget incoming outgoing (witnessed L.edges ho h) ha ?_ ?_ tel pos root step edge
  · exact fun j hj r b => (hz j hj r b).zero (fiber_normal F₀ group j hj)
  · exact fun d hd r => (Law.abs_avg_le _ _).trans
      ((hle d hd r).bound (fiber_graft_normal F₀ key d hd))

end
end IntervalSums.TurnRead.Physical.Build.Closed
