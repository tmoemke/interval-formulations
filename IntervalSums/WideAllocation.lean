/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SparseAllocation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sparse comparison records on a common set of names

At a given tuple at most R walks are needed, but a neighboring tuple
can have a different budget. Extend every record by empty entries up
to the common width Rmax. Only R contributes to its encoding length.
-/

namespace IntervalSums.Comparison.Batch.Budget
open Finset Classical
noncomputable section

variable {P Rmax R v h T b : ℕ}

/-- Keep the same pivot and walk numbers wherever both widths contain
them. A newly introduced slot always carries an empty record. -/
def widen (Rmax : ℕ) (r : Entry P R T) : Entry P Rmax T :=
  fun i => if hi : i.1.2.val < R then r ((i.1.1,⟨i.1.2.val,hi⟩),i.2) else none

def wide (P Rmax R v h T : ℕ) : Finset (Entry P Rmax T) :=
  (sparse P R v h T).image (widen Rmax)

theorem wide_le_sparse (P Rmax R v h T : ℕ) :
    (wide P Rmax R v h T).card ≤ (sparse P R v h T).card :=
  card_image_le

theorem wide_card (Rmax R h T : ℕ) (hp : P ≤ v * 2^b) :
    (wide P Rmax R v h T).card ≤ 2^(v*(b+3) + R + (36*T+11) * R) :=
  (wide_le_sparse ..).trans (sparse_card R h T hp)

theorem widen_leftInverse (hR : R ≤ Rmax) :
    Function.LeftInverse (widen R) (widen Rmax (P := P) (R := R) (T := T)) := by
  intro r
  funext i
  simp only [widen,dif_pos (i.1.2.isLt.trans_le hR),dif_pos i.1.2.isLt]

theorem wide_card_eq (hR : R ≤ Rmax) :
    (wide P Rmax R v h T).card = (sparse P R v h T).card :=
  card_image_of_injective _ (widen_leftInverse hR).injective

/-- Restricting to the first R walk names gives the local record back.
Thus a code for the local record is a code for the shared one. -/
def wideEmbedding (hR : R ≤ Rmax) : ↥(wide P Rmax R v h T) ↪ ↥(sparse P R v h T) where
  toFun r := ⟨widen R r.val, by
    obtain ⟨u,hu,he⟩ := mem_image.mp r.property
    rw [← he,widen_leftInverse hR u]
    exact hu⟩
  inj' := by
    rintro ⟨r,hr⟩ ⟨s,hs⟩ he
    obtain ⟨r,_,rfl⟩ := mem_image.mp hr
    obtain ⟨s,_,rfl⟩ := mem_image.mp hs
    have hh : widen R (widen Rmax r) = widen R (widen Rmax s) := congrArg Subtype.val he
    rw [widen_leftInverse hR r,widen_leftInverse hR s] at hh
    exact Subtype.ext (congrArg (widen Rmax) hh)

theorem wide_member (l : Fin P → ℕ) (hl : (∑ i, l i) ≤ R)
    (hv : (univ.filter fun i => 0 < l i).card ≤ v) (r : Entry P Rmax T)
    (yes : ∀ i ∈ active Rmax l, (fun u => r (i,u)) ∈ requests h T)
    (no : ∀ i ∉ active Rmax l, ∀ u, r (i,u) = none) :
    r ∈ wide P Rmax R v h T := by
  let k := fun i => min (l i) Rmax
  have hk : (∑ i, k i) ≤ R := (sum_le_sum (fun i _ => min_le_left (l i) Rmax)).trans hl
  have hk' : (univ.filter fun i => 0 < k i).card ≤ v := by
    apply le_trans _ hv
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (min_le_left _ _)⟩
  refine mem_image.mpr ⟨widen R r,sparse_member k hk hk' _ ?_ ?_,?_⟩
  · intro i hi
    have ⟨hi',hi''⟩ := lt_min_iff.mp (mem_filter.mp hi).2
    simpa only [widen,dif_pos hi''] using
      yes (i.1,⟨i.2.val,hi''⟩) (mem_filter.mpr ⟨mem_univ _,hi'⟩)
  · intro i hi u
    by_cases hlt : i.2.val < Rmax
    · simp only [widen,dif_pos hlt]
      apply no
      intro hx
      exact hi (mem_filter.mpr ⟨mem_univ _,lt_min (mem_filter.mp hx).2 hlt⟩)
    simp only [widen,dif_neg hlt]
  · funext i
    by_cases hi : i.1.2.val < R
    · simp only [widen,dif_pos hi,dif_pos i.1.2.isLt]
    have hn : i.1 ∉ active Rmax l := by
      intro hx
      have hh := single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i.1.1)
      exact hi ((mem_filter.mp hx).2.trans_le (hh.trans hl))
    simp only [widen,dif_neg hi]
    exact (no _ hn i.2).symm

end
end IntervalSums.Comparison.Batch.Budget
