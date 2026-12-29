/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSlack
public import IntervalSums.PacketAmbiguityTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing rank-based scores without a canonical shift assumption

The intermediate score uses the two exact buckets at the resolution
requested by the selected pattern. A discarded endpoint and an
ambiguous pivot are charged to the same rank-only events as for the
shifted word sampler.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions RankData Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

noncomputable section

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    (R : RankData n V.H) (z : Z)
local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "raw" => rawPayoff P V μ hμ weighted m M R z sel

def exactBuckets : ℝ :=
  if hp : sel ≠ fun _ => none then
    let p : Pattern := ⟨sel,hp⟩
    let l := Cuts.requestBands V.H m h₀ j₀ p
    let label b := Target.bucket (2^l) h₀ (R.r (endpointCut P z b))
    Target.payoff P (Scale.levels P V) p (2^l) z (Target.bucket (2^l) h₀ (R.r (P.addr z).cut))
      (label false) (label true)
  else (P.addr z).score.eval 1 1

local notation "ideal" => exactBuckets P V μ hμ weighted m M R z

private theorem accurate (hc : fee P V R z m < 36) (hg : ¬ Lost R P D₀ m M z) (b : Bool) :
    Target.Accurate (sel b) h₀
      (R.r (if b then (P.addr z).cut else (P.query (P.addr z).index).a))
      (R.r (if b then (P.query (P.addr z).index).b else (P.addr z).cut)) := by
  let i := R.index h₀ (endpointCut P z b)
  let j := j₀
  let l := PatternRoles.lookup V.H m h₀ (Turns.memory _ j) b
  have hm : 0 < m := by
    by_contra! h
    have hh := (Shift.le_penalty (by positivity) (Or.inl (rfl : 0 = 0))).trans_lt hc
    rw [show m = 0 by omega] at hh
    norm_num at hh
  unfold rankSelection
  dsimp only
  split
  · rename_i h
    have he : i = j := h.2.1
    cases b
    · exact he
    exact he.symm
  rename_i h
  by_cases he : 0 < l.val ∧ l.val/2 < m ∧ (if b then j+1 = i else i+1 = j) ∧
      certAt R D₀ h₀ j (endpointCut P z b) l M
  · rw [if_pos he]
    cases b <;> exact he.2.2.1
  rw [if_neg he]
  intro hi'
  by_cases hij : i = j
  · exact hg ⟨b,PatternRoles.singleton m,by simpa [PatternRoles.singleton] using hm,
      Or.inl ⟨rfl,hij⟩,fun hc => h ⟨hm,hij,hc⟩⟩
  have hi : if b then i ≤ j + 1 else j ≤ i + 1 := by cases b <;> exact hi'
  have hne : if b then j+1 = i else i+1 = j := by
    have ho : if b then j ≤ i else i ≤ j := by
      cases b
      · exact Nat.div_le_div_right (R.mono (P.addr z).left)
      · exact Nat.div_le_div_right (R.mono (P.addr z).right)
    split_ifs at hi ho ⊢ <;> omega
  have hh : h₀ ≤ V.H + 1 := Nat.le_succ_of_le ((Scale.levels P V).height_le _)
  have hx : i / 2^(V.H+1-h₀) = 0 := by
    unfold i
    rw [← R.index_add,Nat.add_sub_of_le hh,R.root_index]
  obtain ⟨hl,hl'⟩ : 0 < l.val ∧ l.val / 2 < m :=
    Shift.kept_neighbor hh hx (R.bound (P.addr z).cut) hne hc
  have hr : Shift.Records V.H h₀ (Full.cap m) (R.r (endpointCut P z b)) (!b) l.val := by
    apply (Turns.records l.isLt.le _ _ _ _).mpr
    have ht := lookup_opposite V.H m h₀ hne
    change l = _ at ht
    rw [ht] at hl ⊢
    have hq := (Turns.records (Fin.isLt _).le _ _ _ _).mp (lookup_positive_record hl)
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at hq
    exact hq
  exact hg ⟨b,l,hl',Or.inr ⟨hne,hr⟩,fun hc => he ⟨hl,hl',hne,hc⟩⟩

private theorem exact_check :
    |R.checked P (Scale.levels P V) z - ideal| ≤
      fee P V R z m / 9 + if Lost R P D₀ m M z then 1 else 0 := by
  have hu : |R.checked P (Scale.levels P V) z - ideal| ≤ 1 := by
    have bound {x y x' y' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
        (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1) :
        |(P.addr z).score.eval x y - (P.addr z).score.eval x' y'| ≤ 1 := by
      apply ((P.addr z).score.lip hx hy hx' hy').trans
      rw [max_le_iff,abs_le,abs_le]
      exact ⟨⟨by linarith [hx.1,hx'.2],by linarith [hx'.1,hx.2]⟩,
        ⟨by linarith [hy.1,hy'.2],by linarith [hy'.1,hy.2]⟩⟩
    rw [exactBuckets]
    split
    · exact bound (clip_mem _) (clip_mem _)
        (Target.argument_mem _ _ _ _ _ _ _) (Target.argument_mem _ _ _ _ _ _ _)
    exact bound (clip_mem _) (clip_mem _) ⟨zero_le_one,le_rfl⟩ ⟨zero_le_one,le_rfl⟩
  have hnn := fee_nonneg P V R z m
  split
  · linarith
  rename_i hg
  rw [add_zero]
  by_cases hc : fee P V R z m < 36
  · have ha := accurate P V μ hμ weighted m M R z hc hg
    unfold exactBuckets
    split
    · rename_i hp
      let p : Pattern := ⟨sel,hp⟩
      let l := Cuts.requestBands V.H m h₀ j₀ p
      have he (b : Bool) := Target.argument_read (Scale.levels P V) (P.addr z).index p b
        (Nat.two_pow_pos l) (ha b)
      dsimp only
      apply le_trans _ (show 4 / (↑(2 ^ l : ℕ) : ℝ) ≤ fee P V R z m / 9 from by
        have hq : 2 / (2:ℝ)^l ≤ fee P V R z m / 18 := bands_le_fee P V R z sel
        rw [Nat.cast_pow,Nat.cast_ofNat]
        rw [div_eq_mul_inv] at hq ⊢
        linarith only [hq])
      exact ((P.addr z).score.lip (clip_mem _) (clip_mem _)
        (Target.argument_mem _ _ _ _ _ _ _) (Target.argument_mem _ _ _ _ _ _ _)).trans
        (max_le (he false) (he true))
    rename_i h
    have hs := not_not.mp h
    simp only [hs,Target.Accurate] at ha
    let L := Scale.levels P V
    have he : R.checked P L z = (P.addr z).score.eval 1 1 :=
      congrArg₂ (P.addr z).score.eval
        (Full.far (L.pos _) (L.upper _) (ha false))
        (Full.far (L.pos _) (L.upper _) (ha true))
    rw [he,sub_self,abs_zero]
    exact div_nonneg hnn (by norm_num)
  linarith

private theorem selected_pair (p : Pattern) (hp : sel = p.val) (b : Bool)
    (hb : p.val b ≠ none) :
    Certification.Paired V.H h₀ m (Cuts.requestDistance V.H m h₀ j₀ p b).val b
      (R.index h₀ (endpointCut P z b)) j₀ := by
  let i := R.index h₀ (endpointCut P z b)
  let j := j₀
  let l := PatternRoles.lookup V.H m h₀ (Turns.memory _ j) b
  have he : sel b = p.val b := congrFun hp b
  unfold rankSelection at he
  dsimp only at he
  unfold Cuts.requestDistance
  split at he
  · rename_i h
    rw [← he,if_neg (by decide : (some false : Option Bool) ≠ some true)]
    exact ⟨Or.inl rfl,Or.inl rfl,by rw [if_pos (show (PatternRoles.singleton m).val = 0 from rfl)]; exact h.2.1⟩
  by_cases h : 0 < l.val ∧ l.val/2 < m ∧ (if b then j+1 = i else i+1 = j) ∧
      certAt R D₀ h₀ j (endpointCut P z b) l M
  · rw [if_pos h] at he
    have hne : if b then j+1 = i else i+1 = j := h.2.2.1
    have hl : 0 < l.val := h.1
    have hc : Certification.Paired V.H h₀ m l.val b i j := by
      refine Certification.paired_of_records ?_ l.isLt hne
      unfold l
      rw [lookup_opposite V.H m h₀ hne]
      apply lookup_positive_record
      rw [← lookup_opposite V.H m h₀ hne]
      exact hl
    rw [← he,if_pos rfl]
    exact hc
  rw [if_neg h] at he
  exact False.elim (hb he.symm)

private theorem ambiguity :
    |raw - ideal| ≤ fee P V R z m / 18 + 4 * Ambiguity.cost R D₀ m M (P.addr z).index := by
  let C := Ambiguity.cost R D₀ m M (P.addr z).index
  have hn : 0 ≤ C := sum_nonneg fun _ _ => Ambiguity.error_nonneg ..
  unfold rawPayoff exactBuckets
  split
  · rename_i hp
    let p : Pattern := ⟨sel,hp⟩
    let l := Cuts.requestBands V.H m h₀ j₀ p
    let t := Target.bucket (2^l) h₀ (R.r (P.addr z).cut)
    let d (b : Bool) := Cuts.requestDistance V.H m h₀ j₀ p b
    let x (b : Bool) : PairSample m M :=
      ⟨R.block h₀ (R.index h₀ (endpointCut P z b)),R.block h₀ j₀,Classical.choice inferInstance⟩
    let u b := (D₀).rawLabel h₀ (x b).src (x b).dst (d b) M (endpointCut P z b).val l
    let v b := Target.bucket (2^l) h₀ (R.r (endpointCut P z b))
    refine le_trans (Target.payoff_charge P (Scale.levels P V) p (2^l) z t u v
      (2 / (2:ℝ)^l) (fun _ => 2 * C) (by positivity) (fun _ => by positivity) ?_)
      (add_le_add (bands_le_fee P V R z sel)
        (le_of_eq (by rw [Fintype.sum_bool]; change 2*C+2*C=4*C; ring)))
    intro b hb
    refine ((x b).raw_exact D₀ h₀ (d b) (Scale.levels P V) p (P.addr z).index b t l
      (Cuts.request_upper ..) R (endpointCut P z b) rfl).trans (add_le_add le_rfl ?_)
    have he : Certification.endpoint D₀ (P.addr z).index b = endpointCut P z b := by cases b <;> rfl
    have hc := Ambiguity.pair_cost R D₀ M (d b) (P.addr z).index b
      (R.index h₀ (endpointCut P z b)) j₀ (by rw [he]; rfl) (R.index_mem ..)
      (selected_pair P V μ hμ weighted m M R z p rfl b hb)
    have ha : (D₀).anchor ((P.addr z).index,b) = (endpointCut P z b).val := by cases b <;> rfl
    rw [ha] at hc
    exact hc
  rw [sub_self,abs_zero]
  exact add_nonneg (div_nonneg (fee_nonneg ..) (by norm_num)) (mul_nonneg (by norm_num) hn)

variable [Fintype Z] (w : Z → ℝ)

def exactTotal :=
  ∑ y, w y * exactBuckets P V μ hμ weighted m M R y

def rawTotal :=
  ∑ y, w y * rawPayoff P V μ hμ weighted m M R y (rankSelection P V μ hμ weighted m M R y)

theorem exactTotal_error :
    |(∑ y, w y * R.checked P (Scale.levels P V) y) - exactTotal P V μ hμ weighted m M R w| ≤
      R.penalty P (Scale.levels P V) w m / 9 + lostMass R P D₀ m M w := by
  rw [exactTotal,← sum_sub_distrib,RankData.penalty,budget,sum_div,lostMass,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub,abs_mul,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (exact_check P V μ hμ weighted m M R y) (abs_nonneg _)).trans_eq ?_
  rw [mul_add,mul_ite,mul_one,mul_zero]
  rfl

theorem rawTotal_error :
    |rawTotal P V μ hμ weighted m M R w - exactTotal P V μ hμ weighted m M R w| ≤
      Ambiguity.expenses R D₀ P m M w := by
  rw [rawTotal,exactTotal,← sum_sub_distrib,Ambiguity.expenses,RankData.penalty,budget,
    sum_div,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub,abs_mul,mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (ambiguity P V μ hμ weighted m M R y) (abs_nonneg _)).trans_eq ?_
  rw [mul_add,mul_left_comm _ (4:ℝ)]
  rfl

end
end IntervalSums.TurnRead.Physical.Build
