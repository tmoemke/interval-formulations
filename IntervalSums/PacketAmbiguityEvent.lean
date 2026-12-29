/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAmbiguityValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Worst ambiguity at a given query and meeting distance

For fixed source, direction and distance, there is at most one
possible target. This permits a maximum over the two source cuts
alone, uniform over every address in a query.
-/
namespace IntervalSums.TurnRead.Physical.Ambiguity
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor Certification
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))


def size (h M : ℕ) (l : Fin (Full.cap m)) (i j : ℕ) (x : I × Bool) :=
  (d.ambiguous h (R.block h i) (R.block h j) l M (d.anchor x) : ℝ) /
    (Full.resolution m l.val : ℝ)

def partner (k : ℕ) (b : Bool) (i : ℕ) :=
  if k = 0 then i else if b then i-1 else i+1

def branch (M : ℕ) (l : Fin (Full.cap m)) (v : I) (b : Bool) :=
  let h := d.levels.height v
  let i := R.index h (endpoint d v b)
  let j := partner l.val b i
  if j ∈ R.occupied h ∧ Paired H h m l.val b i j then size R d h M l i j (v,b)
  else 0

def error (m M k : ℕ) (v : I) :=
  if hk : k < Full.cap m then
    max (branch R d M ⟨k,hk⟩ v false) (branch R d M ⟨k,hk⟩ v true)
  else 0

theorem error_nonneg (m M k : ℕ) (v : I) : 0 ≤ error R d m M k v := by
  unfold error
  split
  · apply le_max_of_le_left
    dsimp only [branch]
    split
    · unfold size; positivity
    exact le_rfl
  exact le_rfl

theorem attains (M : ℕ) (l : Fin (Full.cap m)) (v : I)
    (he : 0 < error R d m M l.val v) :
    let h := d.levels.height v
    ∃ (b : Bool) (j : ℕ),
      let i := R.index h (endpoint d v b)
      j ∈ R.occupied h ∧ Paired H h m l.val b i j ∧
        error R d m M l.val v = size R d h M l i j (v,b) := by
  intro h
  have ha : ∃ b, error R d m M l.val v = branch R d M l v b := by
    rw [error,dif_pos l.isLt]
    rcases max_choice (branch R d M l v false) (branch R d M l v true) with e|e
    · exact ⟨false,e⟩
    exact ⟨true,e⟩
  obtain ⟨b,hb⟩ := ha
  dsimp only [branch] at hb
  split at hb
  · rename_i h
    exact ⟨b,_,h.1,h.2,hb⟩
  exact False.elim (he.ne' hb)

theorem covered (M : ℕ) (l : Fin (Full.cap m)) (v : I) (b : Bool) (i j : ℕ)
    (hi : R.index (d.levels.height v) (endpoint d v b) = i)
    (hj : j ∈ R.occupied (d.levels.height v))
    (hp : Paired H (d.levels.height v) m l.val b i j) :
    size R d (d.levels.height v) M l i j (v,b) ≤ error R d m M l.val v := by
  have hj' : partner l.val b i = j := by
    have hg := hp.2.2
    unfold partner
    split_ifs at hg ⊢ <;> omega
  rw [error,dif_pos l.isLt]
  refine le_trans (b := branch R d M l v b) ?_ ?_
  · dsimp only [branch]
    rw [hi,hj',if_pos ⟨hj,hp⟩]
  cases b
  · exact le_max_left ..
  exact le_max_right ..

theorem error_event (m M k : ℕ) (v : I) (he : 0 < error R d m M k v) :
    ∃ b : Bool, tagged H (d.levels.height v) m k (!b)
      (R.index (d.levels.height v) (endpoint d v b)) := by
  by_cases hk : k < Full.cap m
  · obtain ⟨b,_,_,hp,_⟩ := attains R d M ⟨k,hk⟩ v he
    exact ⟨b,hp.1⟩
  rw [error,dif_neg hk] at he
  exact False.elim ((lt_irrefl _) he)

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
end IntervalSums.TurnRead.Physical.Ambiguity
