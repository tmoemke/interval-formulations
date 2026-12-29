/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBins

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The loss of testing the two source endpoints -/

namespace IntervalSums.Upper.Uniform.Incidences
open Finset Classical
noncomputable section

variable {J : Type} [Fintype J] (g : Incidences J)

def mismatch (l u a b t : ℕ) : Prop :=
  ¬ (g.admit a b t ↔ l ≤ t ∧ t < u)

def loss (l u a b : ℕ) : ℝ :=
  ∑ j, if g.mismatch l u a b (g.cut j) then |g.weight j| else 0

theorem loss_nonneg (l u a b : ℕ) : 0 ≤ g.loss l u a b :=
  sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl

theorem loss_le {l u : ℕ} (hl : g.lo ≤ l) (hu : u ≤ g.hi) (a b : ℕ) :
    g.loss l u a b ≤ g.mass := by
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i h
    have h' : g.inside (g.cut j) := by
      by_contra ht
      exact h (iff_of_false (fun h => ht h.1)
        (fun h => ht ⟨hl.trans h.1,h.2.trans_le hu⟩))
    rw [localWeight,if_pos h']
  exact abs_nonneg _

theorem missed {l u t : ℕ} (hl : g.lo ≤ l) (hu : u ≤ g.hi)
    (ht : g.mismatch l u (g.bin l) (g.bin u) t) :
    l ≤ t ∧ t < u ∧ (g.bin (t+1) ≤ g.bin l ∨ g.bin u ≤ g.bin t) := by
  have he : l ≤ t ∧ t < u := Classical.byContradiction fun h =>
    ht (iff_of_false (fun h' => h (g.sound h')) h)
  refine ⟨he.1,he.2,?_⟩
  by_contra! h
  exact ht (iff_of_true ⟨⟨hl.trans he.1,he.2.trans_le hu⟩,h⟩ he)

private theorem side_bound {l u : ℕ} (hl : g.lo ≤ l) (hu : u ≤ g.hi) (hle : l ≤ u)
    (p : ℕ → Prop) [DecidablePred p] (h : ∀ t, p t → l ≤ t ∧ t < u) (hb : g.bin u ≤ g.bin l)
    (hc : 0 < g.count) :
    (∑ j, if p (g.cut j) then |g.weight j| else 0) ≤ g.mass / g.count := by
  apply le_trans _ (g.same_bin hc hb)
  unfold «prefix» Grid.massBelow
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i ht
    obtain ⟨h₁,h₂⟩ := h _ ht
    have hi : g.inside (g.cut j) := ⟨hl.trans h₁,h₂.trans_le hu⟩
    rw [if_pos h₂,if_neg h₁.not_gt,sub_zero,localWeight,if_pos hi]
  apply sub_nonneg.mpr
  split_ifs <;> first | exact abs_nonneg _ | exact le_rfl | omega

theorem loss_correct {l u : ℕ} (hl : g.lo ≤ l) (hu : u ≤ g.hi) (hle : l ≤ u)
    (hc : 0 < g.count) :
    g.loss l u (g.bin l) (g.bin u) ≤ 2 * g.mass / g.count := by
  let p (t : ℕ) := l ≤ t ∧ t < u ∧ g.bin (t+1) ≤ g.bin l
  let q (t : ℕ) := l ≤ t ∧ t < u ∧ g.bin u ≤ g.bin t
  have hp : (∑ j, if p (g.cut j) then |g.weight j| else 0) ≤ g.mass / g.count := by
    let s := (Icc l u).filter fun z => g.bin z ≤ g.bin l
    have hs : s.Nonempty := ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hle⟩,le_rfl⟩⟩
    obtain ⟨hd,hb⟩ := mem_filter.mp (max'_mem s hs)
    obtain ⟨hl',hu'⟩ := mem_Icc.mp hd
    refine g.side_bound hl (hu'.trans hu) hl' p (fun t ht => ⟨ht.1,?_⟩) hb hc
    exact le_max' s _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := ht.1; omega,ht.2.1⟩,ht.2.2⟩)
  have hq : (∑ j, if q (g.cut j) then |g.weight j| else 0) ≤ g.mass / g.count := by
    let s := (Icc l u).filter fun z => g.bin u ≤ g.bin z
    have hs : s.Nonempty := ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨hle,le_rfl⟩,le_rfl⟩⟩
    obtain ⟨hd,hb⟩ := mem_filter.mp (min'_mem s hs)
    obtain ⟨hl',hu'⟩ := mem_Icc.mp hd
    refine g.side_bound (hl.trans hl') hu hu' q (fun t ht => ⟨?_,ht.2.1⟩) hb hc
    exact min'_le s _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht.1,ht.2.1.le⟩,ht.2.2⟩)
  rw [two_mul,add_div]
  refine le_trans ?_ (add_le_add hp hq)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i h
    obtain ⟨h₁,h₂,h₃|h₃⟩ := g.missed hl hu h
    · rw [if_pos (show p (g.cut j) from ⟨h₁,h₂,h₃⟩)]
      exact le_add_of_nonneg_right (ite_nonneg (abs_nonneg _) le_rfl)
    rw [if_pos (show q (g.cut j) from ⟨h₁,h₂,h₃⟩)]
    exact le_add_of_nonneg_left (ite_nonneg (abs_nonneg _) le_rfl)
  exact add_nonneg (ite_nonneg (abs_nonneg _) le_rfl) (ite_nonneg (abs_nonneg _) le_rfl)

end
end IntervalSums.Upper.Uniform.Incidences
