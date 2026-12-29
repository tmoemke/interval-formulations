/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniqueness of the guesses in the threshold test
-/
namespace IntervalSums.Anchor.Subdivision.Slice
open Classical Finset Comparison.Pivot.Band
noncomputable section

variable {a D f N i : ℕ} {z : ℕ → ℝ} {g : ℝ} {c : Cell} {p : List Bool}
    {s t : Finset ℕ}
    (W : Witness z D a (localBits D) f (perfect a).size g c)

def rounded (D f : ℕ) (c : Cell) (p : List Bool) (s : Finset ℕ) (v : ℝ) :=
  (refineCell (follow c p) (levels D (localBits D) (f+1-p.length) s) v).lo

theorem anchor_eq (hi : i < (perfect a).size) :
    W.anchor i = rounded D f c (W.path i)
      (enclosed (perfect a).size z (follow c (W.path i))) (z i) := by
  rw [← block_enclosed W hi]
  exact congrArg Cell.lo (forest_grid W.hl W.hr i hi).2

theorem gate_iff (hi : i < (perfect a).size) (x : ℝ)
    (hs : s ⊆ range (perfect a).size) (ht : t ⊆ range (perfect a).size) :
    (∀ j ∈ range (perfect a).size, gateMember c p s t j (z j) ∧
      (j = i → validEnd D a g c p s t ∧ i ∈ s ∧ rounded D f c p s (z j) ≤ x)) ↔
    s = enclosed (perfect a).size z (follow c p) ∧
    t = enclosed (perfect a).size z (follow c p.dropLast) ∧
    W.path i = p ∧ W.anchor i ≤ x := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := (gateMember_iff hs ht).mp (fun j hj => (h j hj).1)
    obtain ⟨ha,hb,hc⟩ := (h i (mem_range.mpr hi)).2 rfl
    have hu := (leaf_path_iff W hi p).mpr ⟨(mem_enclosed.mp hb).2,ha⟩
    exact ⟨rfl,rfl,hu,by rw [anchor_eq W hi,hu]; exact hc⟩
  rintro ⟨rfl,rfl,rfl,hx⟩ j hj
  refine ⟨(gateMember_iff hs ht).mpr ⟨rfl,rfl⟩ j hj,?_⟩
  rintro rfl
  have hp := (leaf_path_iff W hi _).mp rfl
  exact ⟨hp.2,mem_enclosed.mpr ⟨hi,hp.1⟩,(anchor_eq W hi).symm.trans_le hx⟩

def options (N f : ℕ) :=
  paths f ×ˢ (range N).powerset ×ˢ (range N).powerset

theorem options_card (N f : ℕ) :
    (options N f).card ≤ (f+2)*2^(f+1) * (2^N * 2^N) := by
  rw [options,card_product,card_product,card_powerset,card_range]
  exact Nat.mul_le_mul_right _ (paths_card f)

theorem gate_sum (hi : i < (perfect a).size) (x : ℝ) :
    (∑ r ∈ options (perfect a).size f, ∏ j ∈ range (perfect a).size,
      gate D a f g c r.1 r.2.1 r.2.2 x i j (z j)) =
      if W.anchor i ≤ x then 1 else 0 := by
  let p := W.path i
  let s := enclosed (perfect a).size z (follow c p)
  let t := enclosed (perfect a).size z (follow c p.dropLast)
  have he : (p,s,t) ∈ options (perfect a).size f := by
    exact mem_product.mpr ⟨mem_paths (W.depth i hi),mem_product.mpr
      ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (filter_subset _ _)⟩⟩
  rw [sum_eq_single_of_mem _ he]
  · simp only [gate,prod_ite_zero,prod_const_one]
    refine if_congr ?_ rfl rfl
    exact (gate_iff W hi x (p:=p) (s:=s) (t:=t) (filter_subset _ _) (filter_subset _ _)).trans
      (by simp [p,s,t])
  rintro ⟨v,u,w⟩ hv hn
  simp only [options,mem_product,mem_powerset] at hv
  simp only [gate,prod_ite_zero]
  apply if_neg
  intro h
  obtain ⟨rfl,rfl,rfl,_⟩ := (gate_iff W hi x hv.2.1 hv.2.2).mp h
  exact hn rfl

end
end IntervalSums.Anchor.Subdivision.Slice

