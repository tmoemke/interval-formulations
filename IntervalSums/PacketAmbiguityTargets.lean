/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAmbiguityMean
public import IntervalSums.PacketRawWeighted

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Charging the actual ambiguity at each sampled target

Both the singleton and the neighboring selection use the same
source subdivision as the corresponding ordered pair in the
rank-only ambiguity bound.
-/
namespace IntervalSums.TurnRead.Physical.Ambiguity
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor Certification
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))


theorem pair_cost (M : ℕ) (l : Fin (Full.cap m)) (v : I) (b : Bool) (i j : ℕ)
    (hi : R.index (d.levels.height v) (endpoint d v b) = i)
    (hj : j ∈ R.occupied (d.levels.height v))
    (hp : Paired H (d.levels.height v) m l.val b i j) :
    let h := d.levels.height v
    2 / (2:ℝ)^(m-l.val/2) *
      (d.ambiguous h (R.block h i) (R.block h j) l M (d.anchor (v,b)) : ℝ) ≤
        2 * cost R d m M v := by
  intro h
  have hh := covered R d M l v b i j hi hj hp
  have he : error R d m M l.val v ≤ cost R d m M v :=
    single_le_sum (f := fun k => error R d m M k v)
      (fun _ _ => error_nonneg _ _ _ _ _ _) (mem_range.mpr (Nat.lt_succ_of_lt l.isLt))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh.trans he) (by norm_num : (0:ℝ) ≤ 2))
  unfold size Full.resolution h
  push_cast
  exact le_of_eq (by ring)

end
end IntervalSums.TurnRead.Physical.Ambiguity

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

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)

open RankData

local notation "coords" => heights P V μ hμ weighted
local notation "lev" => RankData.level P (Scale.levels P V)

theorem ambiguity_covered (z : Z) (b : Bool) :
    (H.targetPacket z).ambiguityCharge H.ranks z b ≤
      2 * Ambiguity.cost H.ranks coords m M (P.addr z).index := by
  let i := H.ranks.index (lev z) (endpointCut P z b)
  let j := H.ranks.index (lev z) (P.addr z).cut
  have hh : (H.targetPacket z).height = lev z := (H.target_spec z).2.1.symm
  have he : Certification.endpoint coords (P.addr z).index b = endpointCut P z b := by
    cases b <;> rfl
  have hi : H.ranks.index (lev z) (Certification.endpoint coords (P.addr z).index b) = i := by
    rw [he]
  have hj : j ∈ H.ranks.occupied (lev z) := H.ranks.index_mem ..
  have ha : (coords).anchor ((P.addr z).index,b) = (endpointCut P z b).val := by cases b <;> rfl
  have hg (l : Fin (Full.cap m)) (hp : Certification.Paired V.H (lev z) m l.val b i j) :=
    Ambiguity.pair_cost H.ranks coords M l (P.addr z).index b i j hi hj hp
  unfold Packet.ambiguityCharge
  cases hs : (H.targetPacket z).selection z b with
  | none =>
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Ambiguity.error_nonneg ..)
  | some c =>
    dsimp only [Packet.rawPair,PairSample.ambiguous]
    cases c
    · have hp : Certification.Paired V.H (lev z) m 0 b i j :=
        ⟨Or.inl rfl,Or.inl rfl,by rw [if_pos rfl]; exact ((H.self_target z b).mp hs).2.1⟩
      have hu := hg (PatternRoles.singleton m) hp
      rw [ha] at hu
      rw [hh]
      exact hu
    obtain ⟨hl,_,hne,_⟩ := (H.near_target z b).mp hs
    let l := PatternRoles.lookup V.H m (lev z) (Turns.memory _ j) b
    have hc : Certification.Paired V.H (lev z) m l.val b i j := by
      refine Certification.paired_of_records ?_ l.isLt hne
      unfold l
      rw [lookup_opposite V.H m (lev z) (show if b then j+1 = i else i+1 = j from hne)]
      apply lookup_positive_record
      rw [← lookup_opposite V.H m (lev z) (show if b then j+1 = i else i+1 = j from hne)]
      exact hl
    have hu := hg l hc
    rw [ha] at hu
    have ht := node_count (T := T) (H.targetNode z)
    have hd : distances P V m (H.targetPacket z).tuple (H.targetPacket z).height b = l := by
      have hu := H.forecast_lookup (H.targetTuple z) ht (H.target_spec z).1 b
      refine hu.trans ?_
      rw [← H.actual_index (t := H.targetTuple z) ht (H.target_spec z)]
      change PatternRoles.lookup V.H m (H.targetPacket z).height
        (Turns.memory _ (H.ranks.index (H.targetPacket z).height (P.addr z).cut)) b = _
      rw [hh]
    rw [hd,hh]
    exact hu

include H in
theorem ambiguity_error (w : Z → ℝ) :
    |rawValue w T - exactScore w T| ≤ Ambiguity.expenses H.ranks coords P m M w := by
  rw [H.rawValue_eq,H.exactScore_eq,exactSum,H.exact_targets]
  refine (H.raw_exact_weighted w).trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h := sum_le_sum (s := (univ : Finset Bool)) (fun b _ => H.ambiguity_covered z b)
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg (w z))).trans_eq (by ring)

end VerifierTree
end
end IntervalSums.TurnRead.Physical
