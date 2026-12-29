/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketZeroEntryDefs
public import IntervalSums.PacketZero
public import IntervalSums.PacketTariff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Entry value of the zero-source tariff

The tariff is supported at the first band of a pattern, if it has
any bands. Its amount carries the absolute address weights, and the
sign in the tariff restores the original objective coefficient. Adding
the single-label contribution and the telescoped population leaves
the full proxy payoff relative to the score at (1,1).
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

namespace Packet

variable [Fintype Z] (a : Packet P V hε hε' μ hμ weighted hn α raw W)
    (w : Z → ℝ) (R : RankData n V.H) (p : Pattern)

local notation "tariff" => baseTariff P V w R

theorem amount_base_first (hl : (src a.tuple).2 ≠ none) (hd : 0 < a.bandCount p) :
    a.amount w tariff (a.firstRole p ⟨0,hd⟩) =
      ∑ z, if a.startsAt w p z then w z * a.baseDifference R p z else 0 := by
  rw [amount_eq]
  refine Eq.trans ?_ ((a.schedule w).signed_avg (src a.tuple) (0,p,0) hl (a.baseDifference R p))
  refine congrArg (fun f => a.total w (0,p,0) *
    ((a.schedule w).address (src a.tuple) (0,p,0)).avg f) ?_
  funext z
  cases z <;> rfl

theorem amount_base_later (j : Fin (a.bandCount p)) (hj : j.val ≠ 0) :
    a.amount w tariff (a.firstRole p j) = 0 := by
  refine sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
  unfold price baseTariff
  exact if_neg hj

theorem amount_base_pattern (hl : (src a.tuple).2 ≠ none) :
    (∑ j : Fin (a.bandCount p), a.amount w tariff (a.firstRole p j)) =
      ∑ z, if a.startsAt w p z ∧ 0 < a.bandCount p then w z * a.baseDifference R p z else 0 := by
  by_cases hd : 0 < a.bandCount p
  · rw [sum_eq_single_of_mem ⟨0,hd⟩ (mem_univ _)]
    · simp only [hd,and_true,a.amount_base_first w R p hl hd]
    · exact fun j _ hj => a.amount_base_later w R p j (fun h => hj (Fin.ext h))
  · refine Eq.trans (sum_eq_zero (fun j _ => (hd ((Nat.zero_le _).trans_lt j.isLt)).elim)) ?_
    simp [hd]

omit [Fintype Z] in
theorem weighted_startAdjustment (z : Z) :
    (∑ p : Pattern, if a.startsAt w p z ∧ 0 < a.bandCount p then
      w z * a.baseDifference R p z else 0) =
    if a.targets z then w z * a.startAdjustment R z else 0 := by
  by_cases ht : a.targets z
  · rw [if_pos ht]
    by_cases hw : w z = 0
    · simp [hw]
    unfold startAdjustment
    split
    · rename_i hp
      let p : Pattern := ⟨a.selection z,hp⟩
      have hs : a.startsAt w p z :=
        (a.startsAt_iff w z p).mpr ⟨ht.1,hw,ht.2.1,rfl,ht.2.2⟩
      rw [sum_eq_single_of_mem p (mem_univ _)]
      · simp only [hs,true_and]
        change (if 0 < a.bandCount p then w z * a.baseDifference R p z else 0) =
          w z * (if 0 < a.bandCount p then a.baseDifference R p z else 0)
        split <;> simp
      · intro p' _ hn
        exact if_neg fun h => hn (Subtype.ext h.1.2.2.2.1.symm)
    · rename_i hp
      rw [mul_zero]
      exact sum_eq_zero fun p _ => if_neg fun h =>
        p.property (h.1.2.2.2.1.symm.trans (not_not.mp hp))
  · rw [if_neg ht]
    exact sum_eq_zero fun p _ => if_neg fun h => ht
      ⟨h.1.1,h.1.2.2.1,h.1.2.2.2.2⟩

/-- The signed tariff is paid once on the selected pattern precisely
when this target has a nonempty family of bands. -/
theorem entryAmount_base :
    a.entryAmount w tariff =
      ∑ z, if a.targets z then w z * a.startAdjustment R z else 0 := by
  by_cases hl : (src a.tuple).2 ≠ none
  · refine Eq.trans ?_ ((sum_startRole (distances P V m a.tuple)
      (level P V a.tuple) (a.amount w tariff)).trans ?_)
    · exact sum_congr rfl fun r _ => if_congr (and_iff_right hl) rfl rfl
    change (∑ p : Pattern, ∑ j : Fin (a.bandCount p),
      a.amount w tariff (a.firstRole p j)) = _
    simp_rw [a.amount_base_pattern w R _ hl]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => a.weighted_startAdjustment w R z
  · refine Eq.trans (sum_eq_zero (s := univ) (fun r _ => if_neg fun h => hl h.1)) ?_
    exact (sum_eq_zero fun z _ => if_neg fun h => hl h.1).symm

theorem entry_proxyPayoff :
    unitBase w a + a.entryAmount w tariff +
        (∑ z, if a.targets z then w z * a.proxyCorrection R z else 0) =
      ∑ z, if a.targets z then w z *
        (a.proxyPayoff R z - (P.addr z).score.eval 1 1) else 0 := by
  rw [unitBase,a.entryAmount_base w R,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases ht : a.targets z
  · simp only [if_pos ht,← mul_add,a.proxyPayoff_balance R z]
  · simp [ht]

end Packet

namespace VerifierTree
variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)

include hx

theorem startScore_proxyPayoff :
    let a := x.top.2.2.2.2
    unitBase weight a + a.entryAmount weight (baseTariff P V weight H.ranks) + startScore weight x =
      ∑ z, if a.targets z then weight z *
        (a.proxyPayoff H.ranks z - (P.addr z).score.eval 1 1) else 0 := by
  intro a
  rw [H.startScore_target hx]
  exact a.entry_proxyPayoff weight H.ranks

end VerifierTree

end
end IntervalSums.TurnRead.Physical
