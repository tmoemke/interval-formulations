/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalTally

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Additive tally on projected legal trees

At each height and each cut exactly one labelled tuple owns the cut.
Summing the local fees over that ownership relation gives the required
identity for every fee function, including both compressed charges.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
  Direct Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

variable {n k m M : ℕ} {S A I Z C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

namespace PacketPlan

variable (L : PacketPlan (k := k) P V μ hμ mode hn m M)

local notation "D₀" => heights P V μ hμ mode
local notation "q" => L.proj
local notation "R" => projectedRanks L.proj

variable [Fintype (Choice P V k)]

def HasWidths : Prop :=
  ∃ e : L.T → Bool → Option ℕ, ∀ x : Flow.Tree L.T, L.system.Accepted x →
    Witnessed L.draws x → ∀ t : L.T, 0 < x.count t → (src ((q).tuple t)).2 ≠ none →
      Tally.Accurate (m := m) D₀ (R x) ((q).tuple t) (e t)

variable {x : Flow.Tree L.T} (hx : L.system.Accepted x)

include hx in
omit [Fintype (Choice P V k)] in
theorem covers_count (h : Fin (V.H+1)) (c : Fin (n+1)) :
    (∑ j : x.Node, if Tally.covers ((q).tuple (x.tupleAt j)) h c then (1:ℝ) else 0) = 1 := by
  let g : Fin (2^k) → ℝ := fun _ => 1
  have he := read id c g (carries k) le_rfl h.isLt.le ((q).accepted hx)
  rw [Flow.Tree.map_total,← Flow.Tree.sum_nodes] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  unfold Tally.covers observe localRead
  cases (src ((q).tuple (x.tupleAt j))).2 <;> simp [g,level,eq_comm]

theorem additive (hk : Full.cap m ≤ k) (hw : L.HasWidths) (F : Fee n m) :
    ∃ f : L.T → ℝ, ∀ x : Flow.Tree L.T, L.system.Accepted x →
      Witnessed L.draws x → x.total f = Site.tally (R x) D₀ M F := by
  obtain ⟨e,he⟩ := hw
  refine ⟨fun t => Tally.charge D₀ ((q).tuple t) M F (e t),?_⟩
  intro x hx hpos
  let ω : Legal (TurnRead.base P V k) := ⟨x.map (q).tuple,(q).accepted hx⟩
  have hr (c) : (R x).r c = TurnRead.rank ω.val c := by
    rw [projectedRanks,dif_pos ((q).accepted hx)]
    rfl
  have hit (j : x.Node) : 0 < x.count (x.tupleAt j) :=
    Flow.Tree.count_top_of_mem_subtrees (List.get_mem x.subtrees j)
  have hc (j : x.Node) : 0 < ω.val.count ((q).tuple (x.tupleAt j)) :=
    Flow.Tree.positive_map _ (hit j)
  rw [← x.sum_nodes]
  simp_rw [fun j => Tally.charge_eq D₀ (R x) _ hr M F _ hk (hc j)
    (he x hx hpos (x.tupleAt j) (hit j))]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  by_cases hg : G.Realized (R x)
  · have hh := congrArg (· * G.fee D₀ M F) (L.covers_count hx G.h G.lo)
    simpa only [hg,true_and,if_true,sum_mul,ite_mul,one_mul,zero_mul] using hh
  simp [hg]

end PacketPlan

variable [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [Fintype Z]
    {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ}
    (h : Admissible P V m B s) (w : Z → ℝ) (b : Site.CoverSeed n m)

local notation "trees" => fun ω : Legal (base P V k) => ω.val
local notation "X₀" => legalRanks (k := k) P V
local notation "D₀" => heights P V μ hμ false
local notation "α₀" => Mixed.alpha (fun z => (P.addr z).index) w
local notation "code" => EndpointMode.coded (Site.rule D₀ α₀ b)

variable (L : PacketPlan (k := k) P V μ hμ
    (.coded (Site.rule (heights P V μ hμ false) (Mixed.alpha (fun z => (P.addr z).index) w) b)) hn m M)
local notation "layout" => (legalInstall P V μ hμ code hn m M L.verify L.search).catalogue.layout trees
local notation "R₀" => projectedRanks L.proj

theorem CodedPayment.ofWidths
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hk : Full.cap m ≤ k) (hw : L.HasWidths) (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (hmk : (feasible L.edges ho h).law.avg (fun x => markCharges P V μ hμ α₀ b (R₀ x) (seed x) w) ≤
      4 * (feasible L.edges ho h).law.avg (fun x => ∑ G : Site n V.H m, G.codedBudget (R₀ x) D₀ α₀ b M))
    (hscore : |eval s (codedProxy P V μ hμ m M X₀ w b) -
      (feasible L.edges ho h).law.avg (fun x => ∑ z, w z * codedValue P V μ hμ α₀ b (R₀ x) (seed x) z)| ≤
        2592 / (2:ℝ)^m * IntervalSums.mass w) :
    CodedPayment h w b L ho :=
  ⟨seed,L.additive hk hw,hmk,hscore⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed
