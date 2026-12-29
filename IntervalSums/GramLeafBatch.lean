/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafRow
public import IntervalSums.GramSliceDescend
public import IntervalSums.GramMany

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A finite rational tree automaton for one physical row

Sum over monotone lists of boundary counts. Each list has a three-state
test independent of the number of mark probes in the record. A cut at
the level of an ancestor suffices to address the source block.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Row
open Classical Finset Comparison.Pivot.Band Flow Flow.TreeGram Flow.TreeGram.Automaton Decorated
noncomputable section

variable {a D d f s b U : ℕ} {hU : 0 < U} {c : Cell} {g : ℝ} {z : ℕ → ℝ}
    (u : Row a D d f c s b U) (t : Comparison.Seed U hU)

abbrev Lists := Guess (perfect a).size u.sites

def gate (g : ℝ) (v : u.Lists) : ℚ := if u.supports g v then 1 else 0

def factor (v : u.Lists) (j : ℕ) (w : ℝ) : ℚ :=
  if consistent v j w ∧ u.replies t j w then 1 else 0

theorem product (hz : Monotone z) (v : u.Lists) :
    (∏ j ∈ range (perfect a).size, u.factor t v j (z j)) =
      if v = counts (perfect a).size z u.sites ∧ ∀ j < (perfect a).size, u.replies t j (z j)
      then 1 else 0 := by
  have he : (∀ j < (perfect a).size, consistent v j (z j) ∧ u.replies t j (z j)) ↔
      v = counts (perfect a).size z u.sites ∧ ∀ j < (perfect a).size, u.replies t j (z j) := by
    simp only [← counts_iff hz,forall_and]
  split
  · next h => exact prod_eq_one (fun j hj => if_pos (he.mpr h j (mem_range.mp hj)))
  next h =>
    have hn := mt he.mp h
    push Not at hn
    obtain ⟨j,hj,hj'⟩ := hn
    exact prod_eq_zero (mem_range.mpr hj) (if_neg (fun H => hj' H.1 H.2))

theorem tensor (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) :
    ((∑ v : u.Lists, u.gate g v * ∏ j ∈ range (perfect a).size, u.factor t v j (z j) : ℚ) : ℝ) =
      Indexed.compress (W.rows hz s b t) (some u) := by
  simp_rw [product u t hz]
  rw [sum_eq_single_of_mem (counts (perfect a).size z u.sites) (mem_univ _),
    compressed u t W hz]
  · unfold gate
    split_ifs <;> simp_all
  · intro v _ hv
    simp [hv]

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℝ) (r : Fin (n+1)) (h l o : ℕ)

abbrev States := Σ _ : u.Lists, SliceState

theorem states_card :
    Fintype.card u.States = Fintype.card u.Lists * 3 := by
  simp only [States,Fintype.card_sigma,slice_card,sum_const,card_univ,smul_eq_mul]

theorem states_le (F : Comparison.Pivot.Scale (perfect a) (perfect a).size a b s) :
    Fintype.card u.States ≤ 2 ^ (4*Comparison.Pivot.walks s b) := by
  have he : (perfect a).size+1 ≤ s * 2^b := by
    rw [perfect_size,Nat.sub_add_cancel (Nat.two_pow_pos a)]
    exact F.enough
  have hs : u.sites.card ≤ 4 * (s*(b+2)) :=
    u.sites_bound.trans (Nat.mul_le_mul_left _
      ((perfect a).kept_bound u.1.val F.height u.1.property F.pos F.enough))
  rw [states_card]
  apply (Nat.mul_le_mul (ListCode.card_le u.sites.card he) (by decide : 3 ≤ 2^2)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold Comparison.Pivot.walks
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hs s)
    (Nat.mul_le_mul_left b hs)) 2).trans
  nlinarith [F.pos, Nat.zero_le (b*s)]

def readerBelow : Automaton (Decor P X δ H E (TurnRead.rules k)) u.States :=
  sumOf fun v : u.Lists =>
    (descendantBatch r (h+l) (range (perfect a).size) (fun _ => l) (fun _ => o)
      (fun _ => a) (fun j => j+1) (fun j i => u.factor t v j (T i))).scale (u.gate (2^f) v)

variable {x : Flow.Tree (Decor P X δ H E (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)

include hx hr in
theorem readerBelow_value {i : ℕ} (hh : h+l ≤ H+1) (hk : l+a ≤ k)
    (hm : i / 2^l = R.index (h+l) r) (ho : i % 2^l = o) (hi : i ∈ R.occupied h)
    (W : Witness (coords (R.block h i) a T) D a d f (perfect a).size g c)
    (hz : Monotone (coords (R.block h i) a T)) :
    (((u.readerBelow t T r h l o).value x : ℚ) : ℝ) =
      Indexed.compress (W.rows hz s b t) (some u) := by
  rw [← tensor u t W hz, readerBelow, sumOf_value]
  refine congrArg Rat.cast (sum_congr rfl fun v _ => ?_)
  rw [scale_value,descendantBatch_occupied hx hr _ _ _ _ _ _ _ _ (fun _ => i) hh
    (fun _ _ => Nat.le_add_left _ _) (fun _ _ => hk) _ (fun _ _ => hm) (fun _ _ => ho)
    (fun _ _ => by rwa [Nat.add_sub_cancel]), Nat.add_sub_cancel]
  · rw [W.scale]; rfl
  · intro j hj
    rw [perfect_size] at hj
    have := mem_range.mp hj
    omega

include hx hr in
theorem readerAt_value (hh : h ≤ H+1) (hk : a ≤ k)
    (W : Witness (coords (R.block h (R.index h r)) a T) D a d f (perfect a).size g c)
    (hz : Monotone (coords (R.block h (R.index h r)) a T)) :
    (((u.readerBelow t T r h 0 0).value x : ℚ) : ℝ) =
      Indexed.compress (W.rows hz s b t) (some u) :=
  readerBelow_value u t T r h 0 0 hx hr hh (by simpa using hk) (by simp) (by simp [Nat.mod_one])
    (R.index_mem h r) W hz

end
end IntervalSums.Anchor.Subdivision.Slice.Row
