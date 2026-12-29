/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactTail
public import IntervalSums.PacketPolicyOpposite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Dropped anchors in the exact score

Outside the region already paid by a large shift charge, the only
selection error is a failed endpoint certificate at a retained source.
This event is expressed on the global ranks alone.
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
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

open RankData

def Lost {D : ℕ} (R : RankData n D) (P : Instance n A S I Z) (d : Heights n I D)
    (m M : ℕ) (z : Z) :=
  let h := RankData.level P d.levels z
  let j := R.index h (P.addr z).cut
  ∃ (b : Bool) (l : Fin (Full.cap m)),
    let i := R.index h (endpointCut P z b)
    l.val / 2 < m ∧
    ((l.val = 0 ∧ i = j) ∨
      ((if b then j+1 = i else i+1 = j) ∧
       Shift.Records D h (Full.cap m) (R.r (endpointCut P z b)) (!b) l.val)) ∧
    ¬ certAt R d h j (endpointCut P z b) l M

def lostMass {D : ℕ} (R : RankData n D) (P : Instance n A S I Z) (d : Heights n I D)
    (m M : ℕ) (w : Z → ℝ) :=
  ∑ z, if Lost R P d m M z then |w z| else 0

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)

local notation "coords" => heights P V μ hμ weighted
local notation "lev" => RankData.level P (Scale.levels P V)

include H

theorem self_target (z : Z) (b : Bool) :
    (H.targetPacket z).selection z b = some false ↔
      0 < m ∧ H.ranks.index (lev z) (endpointCut P z b) = H.ranks.index (lev z) (P.addr z).cut ∧
        certAt H.ranks coords (lev z) (H.ranks.index (lev z) (P.addr z).cut)
          (endpointCut P z b) (PatternRoles.singleton m) M := by
  have ht := node_count (T := T) (H.targetNode z)
  have he : lev z = (H.targetTuple z).2.2.2.2.height := (H.target_spec z).2.1
  rw [he,H.actual_index (t := H.targetTuple z) ht (H.target_spec z)]
  exact H.self_iff (t := H.targetTuple z) ht (H.target_spec z) b

theorem near_target (z : Z) (b : Bool) :
    let j := H.ranks.index (lev z) (P.addr z).cut
    let i := H.ranks.index (lev z) (endpointCut P z b)
    let l := PatternRoles.lookup V.H m (lev z) (Turns.memory _ j) b
    (H.targetPacket z).selection z b = some true ↔
      0 < l.val ∧ l.val / 2 < m ∧ (if b then j + 1 = i else i + 1 = j) ∧
        certAt H.ranks coords (lev z) j (endpointCut P z b) l M := by
  dsimp only
  have ht := node_count (T := T) (H.targetNode z)
  have he : lev z = (H.targetTuple z).2.2.2.2.height := (H.target_spec z).2.1
  rw [he,H.actual_index (t := H.targetTuple z) ht (H.target_spec z),
    ← H.forecast_lookup (H.targetTuple z) ht (H.target_spec z).1]
  exact H.neighbor_iff (t := H.targetTuple z) ht (H.target_spec z) b

theorem masks_accurate (z : Z) (hc : H.charge z < 36)
    (hg : ¬ Lost H.ranks P coords m M z) (b : Bool) :
    (H.targetPacket z).accurate H.ranks z b := by
  let j := H.ranks.index (lev z) (P.addr z).cut
  let i := H.ranks.index (lev z) (endpointCut P z b)
  have he : (H.targetPacket z).accurate H.ranks z b ↔
      match (H.targetPacket z).selection z b with
      | none => ¬ (if b then i ≤ j + 1 else j ≤ i + 1)
      | some c => if b then j + c.toNat = i else i + c.toNat = j := by
    unfold Packet.accurate Target.Accurate
    dsimp only
    cases (H.targetPacket z).selection z b <;> cases b <;> rfl
  rw [he]
  cases hs : (H.targetPacket z).selection z b with
  | some c =>
    cases c
    · have h : i = j := ((H.self_target z b).mp hs).2.1
      cases b
      · exact h
      · exact h.symm
    · exact ((H.near_target z b).mp hs).2.2.1
  | none =>
    have hm : 0 < m := by
      by_contra! h
      have hh := (Shift.le_penalty (by positivity) (Or.inl (rfl : 0 = 0))).trans_lt hc
      rw [show m = 0 by omega] at hh
      norm_num at hh
    by_cases h : i = j
    · have hg' : certAt H.ranks coords (lev z) j (endpointCut P z b)
          (PatternRoles.singleton m) M := by
        by_contra hn
        exact hg ⟨b,PatternRoles.singleton m,by simpa [PatternRoles.singleton] using hm,Or.inl ⟨rfl,h⟩,hn⟩
      exact False.elim ((Option.some_ne_none false) (((H.self_target z b).mpr ⟨hm,h,hg'⟩).symm.trans hs))
    intro hi
    have hne : if b then j+1 = i else i+1 = j := by
      have ho : if b then j ≤ i else i ≤ j := by
        cases b
        · exact Nat.div_le_div_right (H.ranks.mono (P.addr z).left)
        · exact Nat.div_le_div_right (H.ranks.mono (P.addr z).right)
      split_ifs at hi ho ⊢ <;> omega
    let l := PatternRoles.lookup V.H m (lev z) (Turns.memory _ j) b
    have hh : lev z ≤ V.H + 1 := Nat.le_succ_of_le ((Scale.levels P V).height_le _)
    have hx : i / 2^(V.H+1-lev z) = 0 := by
      unfold i
      rw [← H.ranks.index_add,Nat.add_sub_of_le hh,H.ranks.root_index]
    obtain ⟨hl,hl'⟩ : 0 < l.val ∧ l.val / 2 < m :=
      Shift.kept_neighbor hh hx (H.ranks.bound (P.addr z).cut) hne hc
    have hr : Shift.Records V.H (lev z) (Full.cap m) (H.ranks.r (endpointCut P z b)) (!b) l.val := by
      apply (Turns.records l.isLt.le _ _ _ _).mpr
      have he := lookup_opposite V.H m (lev z) hne
      change l = _ at he
      rw [he] at hl ⊢
      have ho := lookup_positive_record hl
      have hq := (Turns.records (Fin.isLt _).le _ _ _ _).mp ho
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at hq
      exact hq
    have hg' : certAt H.ranks coords (lev z) j (endpointCut P z b) l M := by
      by_contra hn
      exact hg ⟨b,l,hl',Or.inr ⟨hne,hr⟩,hn⟩
    exact (Option.some_ne_none true) (((H.near_target z b).mpr ⟨hl,hl',hne,hg'⟩).symm.trans hs)

theorem exact_at (z : Z) :
    |H.ranks.checked P (Scale.levels P V) z - (H.targetPacket z).exactPayoff H.ranks z| ≤
      H.charge z / 9 + if Lost H.ranks P coords m M z then 1 else 0 := by
  have hh := (H.targetPacket z).exactPayoff_unit H.ranks z
  have hc := H.charge_nonneg z
  split
  · linarith
  rename_i h
  by_cases hp : H.charge z < 36
  · have he : H.maskLoss z = 0 := if_pos (H.masks_accurate z hp h)
    simpa only [he] using H.exact_checked z
  linarith

theorem exact_lost (w : Z → ℝ) :
    |(∑ z, w z * P.value H.decodedWord z) -
     (∑ z, w z * (H.targetPacket z).exactPayoff H.ranks z)| ≤
      3 * ε / 8 * IntervalSums.mass w +
      (H.ranks.penalty P (Scale.levels P V) w m / 9 + lostMass H.ranks P coords m M w) := by
  refine (abs_sub_le _ (∑ z, w z * H.ranks.checked P (Scale.levels P V) z) _).trans
    (add_le_add (H.checked_weighted w) ?_)
  rw [← sum_sub_distrib,RankData.penalty,budget,sum_div,lostMass,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub,abs_mul,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (H.exact_at z) (abs_nonneg _)).trans_eq ?_
  rw [mul_add,mul_ite,mul_one,mul_zero]
  rfl

end VerifierTree

end
end IntervalSums.TurnRead.Physical
