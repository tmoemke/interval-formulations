/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactArgument
public import IntervalSums.PacketIncidenceTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Charging exact label rounding to the stored turns

The target pattern is allowed to be inactive. When active, the
charge is paid by the coarser of the two displacement lookups at
the unique target node. A separate unit loss records any inaccuracy
of the endpoint selection, before accounting for certification.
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
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

namespace VerifierTree

variable (H : VerifierTree weight hk probe T)

include H

def maskLoss (z : Z) : ℝ :=
  if ∀ b, (H.targetPacket z).accurate H.ranks z b then 0 else 1

def maskTotal (w : Z → ℝ) := ∑ z, |w z| * H.maskLoss z

def charge (z : Z) := Shift.penalty V.H (RankData.level P (Scale.levels P V) z)
  (Full.cap m) (H.ranks.center P z) (2^m)

theorem charge_nonneg (z : Z) : 0 ≤ H.charge z :=
  Shift.penalty_nonneg _ _ _ _ (by positivity)

theorem resolution_charge (z : Z) (p : Pattern) :
    4 / (↑(2 ^ ((H.targetPacket z).bandCount p) : ℕ) : ℝ) ≤ H.charge z / 9 := by
  let a := H.targetPacket z
  let s := src a.tuple
  have ht := H.target_spec z
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp ht.1
  let f := fun (t : fullTuple) => cutFee P (Scale.levels P V) m (src t.1) z
  have he : T.total f = 8 * H.charge z :=
    projected_fee H.projected ((Nat.le_add_left _ _).trans hk) z
  rw [← T.sum_nodes] at he
  have hj : f (H.targetTuple z) ≤ 8 * H.charge z := by
    refine le_trans ?_ he.le
    exact single_le_sum (f := fun j => f (T.tupleAt j))
      (fun j _ => cutFee_nonneg _ _ _ _) (mem_univ (H.targetNode z))
  obtain ⟨_,hw⟩ := H.target_witness z
  dsimp only [f] at hj
  rw [hw.tuple] at hj
  have hc : cutFee P (Scale.levels P V) m s z =
      8 * Turns.fee V.H s.1.level.val (Full.cap m) (Turns.memory _ b.val) (2^m) := by
    unfold cutFee
    rw [ht.2.1,show s.2 = some b from hb]
    exact if_pos ⟨rfl,ht.2.2.1,Nat.lt_succ_of_le ht.2.2.2⟩
  have hd : 288 / (↑(2 ^ a.bandCount p : ℕ) : ℝ) ≤ 8 * H.charge z :=
    (pattern_bound m s p hb).trans (hc.ge.trans hj)
  change 4 / (↑(2 ^ a.bandCount p : ℕ) : ℝ) ≤ _
  rw [div_eq_mul_inv] at hd
  rw [div_eq_mul_inv]
  linarith only [hd]

theorem exact_checked (z : Z) :
    |H.ranks.checked P (Scale.levels P V) z - (H.targetPacket z).exactPayoff H.ranks z| ≤
      H.charge z / 9 + H.maskLoss z := by
  let a := H.targetPacket z
  have hc := div_nonneg (H.charge_nonneg z) (by norm_num : (0:ℝ) ≤ 9)
  unfold maskLoss
  split
  · rename_i h
    rw [add_zero]
    by_cases hp : a.selection z = fun _ => none
    · rw [a.exactPayoff_off H.ranks z hp h,sub_self,abs_zero]
      exact hc
    exact (a.exactPayoff_good H.ranks z (H.target_spec z) ⟨a.selection z,hp⟩ rfl h).trans
      (H.resolution_charge z _)
  · exact (a.exactPayoff_unit H.ranks z).trans (le_add_of_nonneg_left hc)

theorem exact_weighted (w : Z → ℝ) :
    |(∑ z, w z * P.value H.decodedWord z) -
     (∑ z, w z * (H.targetPacket z).exactPayoff H.ranks z)| ≤
      3 * ε / 8 * IntervalSums.mass w +
      (H.ranks.penalty P (Scale.levels P V) w m / 9 + H.maskTotal w) := by
  refine (abs_sub_le _ (∑ z, w z * H.ranks.checked P (Scale.levels P V) z) _).trans
    (add_le_add (H.checked_weighted w) ?_)
  rw [← sum_sub_distrib,RankData.penalty,budget,sum_div,maskTotal,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub,abs_mul,mul_div_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (H.exact_checked z) (abs_nonneg _)

theorem exact_total (w : Z → ℝ) :
    |(∑ z, w z * P.value H.decodedWord z) -
     T.total (fun t => ∑ z, if t.2.2.2.2.targets z then
       w z * t.2.2.2.2.exactPayoff H.ranks z else 0)| ≤
      3 * ε / 8 * IntervalSums.mass w +
      (H.ranks.penalty P (Scale.levels P V) w m / 9 + H.maskTotal w) := by
  rw [H.exact_targets]
  exact H.exact_weighted w

end VerifierTree

end
end IntervalSums.TurnRead.Physical
