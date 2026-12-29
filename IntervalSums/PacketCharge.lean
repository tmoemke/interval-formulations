/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketChargeTotal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Charging each address error to its sampled source occurrence

There is at most one chosen source per address and argument. Its exact
endpoint test certifies its incidence in the corresponding policy. Thus
each address receives a contribution already paid for by its share of
the query weight, independently of other addresses of the same query.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

open Finset Comparison.Pivot.Band.MarkRoute
attribute [local instance] Policy.fin

local notation "coords" => heights P V μ hμ weighted

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include H

local notation "h₀" => Packet.height (pkg)
local notation "dist" => distances P V m (Packet.tuple (pkg)) h₀

theorem chosen_argument (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) (b c : Bool)
    (hs : (pkg).selection z b = some c) :
    let dir := if c then some b else none
    let d := if c then (dist) b else PatternRoles.singleton m
    (2:ℝ)⁻¹ ^ (m-d.val/2) * ((pkg).rawPair H.ranks z b).disagreements
      coords h₀ d dir α (endpointCut P z b).val ≤ queryLoss T ((P.addr z).index,b) := by
  let dir := if c then some b else none
  let d := if c then (dist) b else PatternRoles.singleton m
  let j := ((P.addr z).index,b)
  let x := (pkg).rawPair H.ranks z b
  have he : (coords).anchor j = (endpointCut P z b).val := by cases b <;> rfl
  obtain ⟨⟨v,hv,hpair⟩,hc⟩ := H.pair_selected ht hz b c hs
  have hh : h₀ < V.H+2 := (src (pkg).tuple).1.level.isLt
  have hb := queryLoss_term T j h₀ hh dir d hv
  rw [hpair] at hb

  have hel : (coords).eligibleAt h₀ ((coords).T h₀) dir
      (some (Cuts.blockCells (coords).weighted h₀ x.src x.dst ((coords).T h₀) d M)) j := by
    refine ⟨hz.2.1,by cases c <;> simp [dir,j],?_⟩
    change Anchor.Certified _ _ _ ((coords).anchor j)
    rw [he]
    obtain ⟨q,hq,hc'⟩ := hc
    cases Option.some.inj hq
    unfold x Packet.rawPair
    rw [H.actual_index ht hz]
    exact hc'
  change (2:ℝ)⁻¹ ^ (m-d.val/2) * x.argumentLoss coords h₀ d dir α j ≤ _ at hb
  rw [PairSample.argumentLoss,if_pos hel,he] at hb
  exact hb

theorem rawCharge_argument (z : Z) (b : Bool) :
    (H.targetPacket z).rawCharge H.ranks z b ≤ 2 * queryLoss T ((P.addr z).index,b) := by
  unfold Packet.rawCharge
  cases hs : (H.targetPacket z).selection z b with
  | none => exact mul_nonneg (by norm_num) (queryLoss_nonneg ..)
  | some c =>
    have hu := H.chosen_argument (t := H.targetTuple z) (node_count (T := T) _)
      (H.target_spec z) b c hs
    simpa only [div_eq_mul_inv,inv_pow,mul_assoc] using!
      mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)

theorem rawCharge_le (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|) :
    (∑ z, |weight z| * ∑ b, (H.targetPacket z).rawCharge H.ranks z b) ≤
      2 * pairLoss P V hε hε' μ hμ weighted hn α raw T := by
  rw [pairLoss_queries P α weight hα,mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun b _ => H.rawCharge_argument z b

end VerifierTree
end
end IntervalSums.TurnRead.Physical
