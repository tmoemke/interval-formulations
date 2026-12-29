/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactFrequency

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Query events covering lost certificates

An event is recorded only once per query and distance. Any address
with a missing certificate is covered by one of these events. The
two anchor directions give a uniform bound on the event probability.
-/
namespace IntervalSums.TurnRead.Physical.Certification
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))

def endpoint (v : I) (b : Bool) :=
  if b then (d.query v).b else (d.query v).a

omit [Fintype I] in
theorem endpoint_val (v : I) (b : Bool) : (endpoint d v b).val = d.anchor (v,b) := by
  cases b <;> rfl

def Paired (H h m k : ℕ) (b : Bool) (i j : ℕ) :=
  tagged H h m k (!b) i ∧ tagged H h m k b j ∧
  (if k = 0 then i = j else if b then j+1 = i else i+1 = j)

omit [Fintype I] in
theorem paired_of_records {i j : ℕ} {b : Bool} (hr : Shift.Records H h (Full.cap m) (i * 2^h) (!b) k)
    (hk : k < Full.cap m) (hne : if b then j+1 = i else i+1 = j) :
    Paired H h m k b i j := by
  refine ⟨Or.inr hr,Or.inr ?_,by rw [if_neg (show 0 < k from hr.1).ne']; exact hne⟩
  let l : Fin (Full.cap m) := ⟨k,hk⟩
  have he := lookup_record l hr
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos h),← lookup_opposite H m h hne] at he
  have hp : 0 < (lookup H m h (Turns.memory _ j) b).val :=
    (show 0 < l.val from hr.1).trans_eq (congrArg Fin.val he.symm)
  have hc := lookup_positive_record hp
  rw [he] at hc
  exact hc

def Occurs (M : ℕ) (l : Fin (Full.cap m)) (v : I) :=
  let h := d.levels.height v
  ∃ (b : Bool) (i j : ℕ), i ∈ R.occupied h ∧ j ∈ R.occupied h ∧
    Paired H h m l.val b i j ∧ missing R d h i j l M (v,b)

def error (m M k : ℕ) (v : I) : ℝ :=
  if hk : k < Full.cap m then
    if Occurs R d M ⟨k,hk⟩ v then 1 else 0
  else 0

theorem error_nonneg (m M k : ℕ) (v : I) : 0 ≤ error R d m M k v := by
  unfold error
  split_ifs <;> simp

theorem covers {P : Instance n A S I Z} (hd : d.query = P.query) (z : Z)
    (hf : Lost R P d m M z) :
    1 ≤ ∑ k ∈ range (Full.cap m+1), error R d m M k (P.addr z).index := by
  obtain ⟨b,l,_,h,hc⟩ := hf
  let a := endpointCut P z b
  let t := (P.addr z).cut
  let h₀ := d.levels.height (P.addr z).index
  have he : Paired H h₀ m l.val b (R.index h₀ a) (R.index h₀ t) := by
    rcases h with ⟨hl,hi⟩|⟨hne,hr⟩
    · exact ⟨Or.inl hl,Or.inl hl,by rw [if_pos hl]; exact hi⟩
    · apply paired_of_records _ l.isLt hne
      exact ((tag_test R (h := h₀) (m := m) (k := l.val) (!b) a).mpr (Or.inr hr)).resolve_left
        (show 0 < l.val from hr.1).ne'
  have hg : Occurs R d M l (P.addr z).index :=
    ⟨b,_,_,R.index_mem _ _,R.index_mem _ _,he,lost_missing R d _ _ l hd z hc⟩
  have hs : error R d m M l.val (P.addr z).index = 1 := by
    rw [error,dif_pos l.isLt,if_pos hg]
  exact hs.symm.le.trans (single_le_sum (f := fun k => error R d m M k (P.addr z).index)
    (fun _ _ => error_nonneg _ _ _ _ _ _) (mem_range.mpr (Nat.lt_succ_of_lt l.isLt)))

theorem error_event (m M k : ℕ) (v : I) (he : 0 < error R d m M k v) :
    ∃ b : Bool, tagged H (d.levels.height v) m k (!b)
      (R.index (d.levels.height v) (endpoint d v b)) := by
  unfold error at he
  split_ifs at he <;> try exact False.elim ((lt_irrefl _) he)
  rename_i h
  obtain ⟨b,i,j,hi,_,hg,hf⟩ := h
  have hc := (R.mem_block hi (endpoint d v b)).mp (by rw [endpoint_val]; exact hf.1)
  exact ⟨b,hc.symm ▸ hg.1⟩

theorem error_frequency (M : ℕ) (v : I) (hl : L.Normal)
    (hs : Shifts L m) (hk : k ≤ Full.cap m) :
    L.avg (fun R => if 0 < error R d m M k v then 1 else 0) ≤ 8 * frequency k := by
  let f := fun (b : Bool) (R : RankData n H) =>
    if tagged H (d.levels.height v) m k (!b) (R.index (d.levels.height v) (endpoint d v b))
    then (1:ℝ) else 0
  have hf (b : Bool) (R : RankData n H) : 0 ≤ f b R := by unfold f; split <;> simp
  have hg (R : RankData n H) : (if 0 < error R d m M k v then (1:ℝ) else 0) ≤ ∑ b, f b R := by
    split
    · rename_i h
      obtain ⟨b,hb⟩ := error_event R d m M k v h
      exact (le_of_eq (show 1 = f b R from (if_pos hb).symm)).trans
        (single_le_sum (f := fun a => f a R) (fun _ _ => hf _ R) (mem_univ b))
    exact sum_nonneg fun _ _ => hf _ R
  refine (L.avg_mono (g := fun R => ∑ b, f b R) (fun i _ => hg (L.draw i))).trans ?_
  rw [L.avg_sum f]
  refine (sum_le_sum (fun b _ => tag_mean L hl hs (d.levels.height_le v) hk (!b)
    (endpoint d v b))).trans ?_
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  linarith [show 0 ≤ frequency k by unfold frequency; positivity]

end
end IntervalSums.TurnRead.Physical.Certification
