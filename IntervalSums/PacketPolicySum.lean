/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPolicyBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing policy incidences over a sampled derivation

At a fixed anchor, the weighted cost of checking all the relevant
source policies is bounded by the turn penalty at that cut divided
by eighteen. Each query has two incidences, even for equal cuts.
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

omit [Fintype Z] in
theorem projected_anchor {T : Flow.Tree fullTuple} (ht : (G₀).Accepted (T.map Prod.fst))
    (hk : Full.cap m ≤ k) (j : I × Bool) :
    T.total (fun t => anchorFee P V m t.1 j) =
      Shift.penalty V.H ((Scale.levels P V).height j.1) (Full.cap m)
        (rank (T.map Prod.fst) (policyAnchor P j)) (2^m) := by
  let h := (Scale.levels P V).height j.1
  let g := fun u => Turns.fee V.H h (Full.cap m) u (2^m)
  have hh : h ≤ V.H + 1 := Nat.le_succ_of_le ((Scale.levels P V).height_le _)
  have E := read id (policyAnchor P j) g (carries k) hk hh ht
  rw [Flow.Tree.map_total] at E
  exact E.trans (Turns.fee_eq _ _ _ _ _)

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include H

set_option maxHeartbeats 600000 in
theorem policy_one (ht : 0 < T.count t) (dir : Option Bool) (d : Fin (Full.cap m)) :
    (pkg).policyCost (pkg).height dir d ≤
      ∑ j : I × Bool, (if dir = none ∨ dir = some j.2 then |α j.1| else 0) *
        (anchorFee P V m (pkg).tuple j / 36) := by
  have hn' (j : I × Bool) :
      0 ≤ (if dir = none ∨ dir = some j.2 then |α j.1| else 0) *
        (anchorFee P V m (pkg).tuple j / 36) := by
    refine mul_nonneg ?_ (div_nonneg (anchorFee_nonneg _ _ _) (by norm_num))
    split <;> [exact abs_nonneg _; exact le_rfl]
  unfold Packet.policyCost
  split
  · rename_i he
    obtain ⟨hl,hd,hen⟩ := he
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hl.2
    let P₀ := (coords).policy (pkg).height α dir
      ((pkg).endpoints (pkg).height (Cuts.sourceColor dir) d)
    rw [Grid.total,sum_div]
    refine sum_le_sum fun (j : I × Bool) _ => ?_
    change |P₀.α j| / (2:ℝ)^(m-d.val/2) ≤ _
    by_cases hj : P₀.α j = 0
    · rw [hj,abs_zero,zero_div]; exact hn' j
    obtain ⟨he,hdir,hlo,hhi⟩ := H.incidence_bounds ht dir d hen j hj
    have ha : anchorFee P V m (pkg).tuple j =
        Turns.fee V.H (pkg).height (Full.cap m) (Turns.memory _ b.val) (2^m) := by
      unfold anchorFee observe
      rw [he,hb]
      exact if_pos ⟨rfl,hlo,Nat.lt_succ_of_le hhi⟩
    have hw : P₀.α j = α j.1 := by
      unfold P₀ at hj ⊢
      rw [Heights.policy_weight,Heights.certifiedWeight] at hj ⊢
      exact if_pos (by_contra fun h => hj (if_neg h))
    rw [hw,if_pos hdir,ha]
    have h := mul_le_mul_of_nonneg_left (distance_fee _ hb dir d hd) (abs_nonneg (α j.1))
    rw [← mul_div_assoc,mul_comm _ (36:ℝ),mul_div_assoc] at h
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm]
    exact h
  exact sum_nonneg fun j _ => hn' j

theorem policy_local (ht : 0 < T.count t) :
    (pkg).policyBudget ≤ ∑ j : I × Bool, (|α j.1| / 18) * anchorFee P V m (pkg).tuple j := by
  rw [Packet.budget_directions]
  refine le_trans (sum_le_sum fun dir _ => H.policy_one ht dir _) ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.sum_option,Fintype.sum_bool]
  cases e : j.2 <;> simp only [reduceCtorEq,Option.some.injEq,or_self,true_or,or_true,
    if_true,if_false,Bool.false_eq_true] <;> apply le_of_eq <;> ring

def anchorPenalty (j : I × Bool) :=
  Shift.penalty V.H ((Scale.levels P V).height j.1) (Full.cap m)
    (H.ranks.r (policyAnchor P j)) (2^m)

theorem policy_bound :
    T.total (fun t => t.2.2.2.2.policyBudget) ≤
      ∑ j : I × Bool, (|α j.1| / 18) * H.anchorPenalty j := by
  let f := fun (j : I × Bool) (t : fullTuple) => anchorFee P V m t.1 j
  refine le_trans (T.total_le_occurs _ (fun t => ∑ j, (|α j.1| / 18) * f j t) ?_) ?_
  · intro t h
    obtain ⟨_,ht⟩ := H.witness t h
    dsimp only [f]
    rw [ht.tuple]
    exact H.policy_local h
  · rw [Flow.Tree.weighted_total T (fun j => |α j.1| / 18) f]
    exact le_of_eq (sum_congr rfl fun j _ => congrArg (|α j.1| / 18 * ·)
      (projected_anchor H.projected ((Nat.le_add_left _ _).trans hk) j))

end VerifierTree
end
end IntervalSums.TurnRead.Physical
