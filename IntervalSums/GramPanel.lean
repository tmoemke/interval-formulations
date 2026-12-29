/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafBatch
public import IntervalSums.PhysicalJoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a bounded panel of exact answers

Each named leaf requires the two endpoints of its cell and those of
its parent. The two requested answers therefore require at most eight
boundary counts, even when the descriptor paths are long.
-/
namespace IntervalSums.Anchor.Subdivision.Slice
open Classical Finset Comparison.Pivot Comparison.Pivot.Band Labels.Multi
  Flow Flow.TreeGram Flow.TreeGram.Automaton Decorated
noncomputable section

abbrev Marking (a D d f : ℕ) :=
  Σ K : {K : Finset (Fin (perfect a).size) // K.card ≤ 2},
    ↥K.val → LeafName (perfect a).size D f × Comparison.Number d

namespace Marking

variable {a D d f : ℕ} {g : ℝ} {z : ℕ → ℝ} (u : Marking a D d f) (c : Cell)

def sites : Finset ℝ :=
  univ.biUnion (fun i =>
    let p := (u.2 i).1.path
    edges (follow c p) ∪ edges (follow c p.dropLast))

theorem sites_bound : (u.sites c).card ≤ 8 := by
  have he (v : Cell) : (edges v).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ 4 (fun i _ => (card_union_le _ _).trans
    (Nat.add_le_add (he _) (he _)))).trans ?_
  simpa using Nat.mul_le_mul_right 4 u.1.property

abbrev Lists := Guess (perfect a).size (u.sites c)

def supports (g : ℝ) (v : u.Lists c) : Prop :=
  ∀ i, Checks a D g c (readCell v) i.val (u.2 i).1

def replies (j : ℕ) (w : ℝ) : Prop :=
  ∀ i : u.1.val, (perfect a).orderAt 0 i.val = j →
    let e := (u.2 i).1
    (u.2 i).2 = raw (follow c e.path) (e.bits d) d w

theorem supports_iff (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) :
    u.supports c g (counts (perfect a).size z (u.sites c)) ↔
      ∀ i : u.1.val, W.leaf hz i.val = (u.2 i).1 := by
  apply forall_congr'
  intro i
  rw [leaf_iff W hz]
  have he :
      edges (follow c (u.2 i).1.path) ∪ edges (follow c (u.2 i).1.path.dropLast)
        ⊆ u.sites c :=
    subset_biUnion_of_mem (fun j => edges (follow c (u.2 j).1.path) ∪
      edges (follow c (u.2 j).1.path.dropLast)) (mem_univ i)
  exact checks_congr (readCell_counts _ hz (union_subset_iff.mp he).1)
    (readCell_counts _ hz (union_subset_iff.mp he).2)

theorem truth (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) :
    Panel.truth 2 (W.rawAnswer hz) (some u) =
      if u.supports c g (counts (perfect a).size z (u.sites c)) ∧
        (∀ j < (perfect a).size, u.replies c j (z j)) then 1 else 0 := by
  rw [Panel.truth,supports_iff u c W hz]
  congr 1
  apply propext
  simp only [funext_iff,Prod.ext_iff,Witness.rawAnswer,forall_and]
  rw [show (∀ i : u.1.val, W.leaf hz i.val = (u.2 i).1) ↔
      (∀ i, (u.2 i).1 = W.leaf hz i.val) from forall_congr' (fun _ => eq_comm)]
  refine and_congr_right fun hs => ?_
  constructor
  · intro h j _ i hi
    subst j
    have hh := h i
    rw [Witness.value,← hs i] at hh
    exact hh
  intro h i
  rw [Witness.value,← hs i]
  exact h _ (rankEquiv (perfect a) i.val).isLt i rfl

def gate (g : ℝ) (v : (u.Lists c)) : ℚ := if u.supports c g v then 1 else 0

def factor (v : (u.Lists c)) (j : ℕ) (w : ℝ) : ℚ :=
  if consistent v j w ∧ u.replies c j w then 1 else 0

theorem product (hz : Monotone z) (v : (u.Lists c)) :
    (∏ j ∈ range (perfect a).size, u.factor c v j (z j)) =
      if v = counts (perfect a).size z (u.sites c) ∧ ∀ j < (perfect a).size, u.replies c j (z j)
      then 1 else 0 := by
  have he : (∀ j < (perfect a).size, consistent v j (z j) ∧ u.replies c j (z j)) ↔
      v = counts (perfect a).size z (u.sites c) ∧ ∀ j < (perfect a).size, u.replies c j (z j) := by
    simp only [← counts_iff hz,forall_and]
  split
  · next h => exact prod_eq_one (fun j hj => if_pos (he.mpr h j (mem_range.mp hj)))
  next h =>
    have hn := mt he.mp h
    push Not at hn
    obtain ⟨j,hj,hj'⟩ := hn
    exact prod_eq_zero (mem_range.mpr hj) (if_neg (fun H => hj' H.1 H.2))

theorem tensor (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) :
    ((∑ v : (u.Lists c), u.gate c g v * ∏ j ∈ range (perfect a).size, u.factor c v j (z j) : ℚ) : ℝ) =
      Panel.truth 2 (W.rawAnswer hz) (some u) := by
  simp_rw [product u c hz]
  rw [sum_eq_single_of_mem (counts (perfect a).size z (u.sites c)) (mem_univ _),
    truth u c W hz]
  · unfold gate
    split_ifs <;> simp_all
  · intro v _ hv
    simp [hv]

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℝ) (r : Fin (n+1)) (h l o : ℕ)

abbrev States := Σ _ : (u.Lists c), SliceState

theorem states_card :
    Fintype.card (u.States c) = Fintype.card (u.Lists c) * 3 := by
  simp only [States,Fintype.card_sigma,slice_card,sum_const,card_univ,smul_eq_mul]

theorem states_le :
    Fintype.card (u.States c) ≤ 2 ^ (2^a + 10) := by
  have he : (perfect a).size+1 ≤ 2^a * 2^0 := by
    rw [perfect_size,Nat.sub_add_cancel (Nat.two_pow_pos a),pow_zero,mul_one]
  rw [states_card]
  apply (Nat.mul_le_mul (ListCode.card_le (u.sites c).card he) (by decide : 3 ≤ 2^2)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := u.sites_bound c
  omega

def readerBelow : Automaton (Decor P X δ H E (TurnRead.rules k)) (u.States c) :=
  sumOf fun v : (u.Lists c) =>
    (descendantBatch r (h+l) (range (perfect a).size) (fun _ => l) (fun _ => o)
      (fun _ => a) (fun j => j+1) (fun j i => u.factor c v j (T i))).scale (u.gate c (2^f) v)

variable {x : Flow.Tree (Decor P X δ H E (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)

include hx hr in
theorem readerBelow_value {i : ℕ} (hh : h+l ≤ H+1) (hk : l+a ≤ k)
    (hm : i / 2^l = R.index (h+l) r) (ho : i % 2^l = o) (hi : i ∈ R.occupied h)
    (W : Witness (coords (R.block h i) a T) D a d f (perfect a).size g c)
    (hz : Monotone (coords (R.block h i) a T)) :
    (((u.readerBelow c T r h l o).value x : ℚ) : ℝ) =
      Panel.truth 2 (W.rawAnswer hz) (some u) := by
  rw [← tensor u c W hz, readerBelow, sumOf_value]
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
    (((u.readerBelow c T r h 0 0).value x : ℚ) : ℝ) =
      Panel.truth 2 (W.rawAnswer hz) (some u) :=
  readerBelow_value u c T r h 0 0 hx hr hh (by simpa using hk) (by simp) (by simp [Nat.mod_one])
    (R.index_mem h r) W hz

end Marking
end
end IntervalSums.Anchor.Subdivision.Slice
