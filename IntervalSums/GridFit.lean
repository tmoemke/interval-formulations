/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueSampling

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous lists on one source grid

The incoming list and the two outgoing lists can all use the same
source. A request charges at most two indices per slot and at most
one copy of each grid mark. These are separate bounds, so the smaller
of the two capacities suffices even for arbitrarily repeated slots.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Comparison.Pivot.Band
noncomputable section

variable {a q t l : ℕ} {I : Type}

abbrev Lists (q t l : ℕ) :=
  Fin (slots q t l) ⊕ Fin (slots q (t+1) l) ⊕ Fin (slots q (t+1) l)

theorem lists_card (q t l : ℕ) :
    2 * Fintype.card (Lists q t l) = capacity q t l := by
  simp [Lists,capacity,two_mul]

/-- At height a the source has resolution 2^a. A slot on the common
grid q reads every 2^l-th key, scaled back to the source resolution. -/
structure Grid (a q l : ℕ) : Prop where
  common : q ∣ 2^a
  step : 2^l ∣ q

namespace Grid

theorem dyadic {d : ℕ} (hl : l ≤ d) (hd : d ≤ a) : Grid a (2^d) l :=
  ⟨pow_dvd_pow _ hd,pow_dvd_pow _ hl⟩

variable (G : Grid a q l)

def stride (a q l : ℕ) := 2^l * (2^a / q)

include G in
theorem exact_steps : q / 2^l * stride a q l = 2^a := by
  rw [stride,← mul_assoc,Nat.div_mul_cancel G.step,Nat.mul_div_cancel' G.common]

include G in
theorem positive : 0 < q / 2^l := by
  exact Nat.pos_of_ne_zero fun h => by
    have := G.exact_steps
    rw [h,zero_mul] at this
    exact (Nat.two_pow_pos a).ne this

include G in
theorem step_pos : 0 < stride a q l := by
  exact Nat.pos_of_ne_zero fun h => by
    have := G.exact_steps
    rw [h,mul_zero] at this
    exact (Nat.two_pow_pos a).ne this

/-- Translate the one-based grid index into a preorder pivot name. -/
def pivot (j : ℕ) (hj : 0 < j) (hu : j < q / 2^l) : Fin (perfect a).size :=
  (rankEquiv (perfect a)).symm ⟨j * stride a q l - 1, by
    have hv := (Nat.mul_lt_mul_of_pos_right hu G.step_pos).trans_eq G.exact_steps
    have hw := Nat.mul_pos hj G.step_pos
    rw [perfect_size]
    omega⟩

theorem rank (j : ℕ) (hj : 0 < j) (hu : j < q / 2^l) :
    (perfect a).orderAt 0 (G.pivot j hj hu) + 1 = j * stride a q l := by
  rw [← rankEquiv_apply,pivot,Equiv.apply_symm_apply]
  exact Nat.sub_add_cancel (Nat.mul_pos hj G.step_pos)

def tests (cut : I → ℝ) :
    Thresholds (perfect a).leftOf (fun _ : I => q / 2^l) where
  positive _ := G.positive
  key _ j hj hu := G.pivot j hj hu
  ordered _ j hj hu := by
    exact Nat.lt_of_succ_lt_succ (by
      rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,G.rank j hj (Nat.lt_of_succ_lt hu),G.rank (j+1) (Nat.succ_pos _) hu]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) G.step_pos)
  cut := cut

variable [Fintype I] (cut : I → ℝ)

def marks := (Ico 1 (q / 2^l)).attach.image fun j =>
  G.pivot j.val (mem_Ico.mp j.property).1 (mem_Ico.mp j.property).2

theorem marks_card : G.marks.card ≤ q / 2^l := by
  apply card_image_le.trans
  rw [card_attach,Nat.card_Ico]
  exact Nat.sub_le _ _

theorem subset (u : Cut (fun _ : I => q / 2^l)) :
    (G.tests cut).tests.keys u ⊆ G.marks := by
  intro p hp
  obtain ⟨i,hi⟩ := TestSystem.mem_keys _ |>.mp hp
  simp only [Multi.Thresholds.tests,Multi.Thresholds.read,tests] at hi
  split at hi
  · rename_i h
    exact mem_image.mpr ⟨⟨(u i).val,mem_Ico.mpr h⟩,mem_attach _ _,Option.some.inj hi⟩
  contradiction

theorem neighbors (y : Label (fun _ : I => q / 2^l)) :
    ((G.tests cut).tests.neighbors y).card ≤ min (q / 2^l) (2 * Fintype.card I) := by
  refine le_min ?_ ((G.tests cut).tests.neighbors_card y)
  rw [TestSystem.neighbors]
  letI : DecidableEq (Fin (perfect a).size) := Classical.typeDecidableEq _
  exact (card_le_card (union_subset (G.subset cut _) (G.subset cut _))).trans G.marks_card

theorem fits (h : 2 * Fintype.card I ≤ capacity q t l) :
    Fits (G.tests cut) (fun K => K.card ≤ min (q / 2^l) (capacity q t l)) := by
  intro y K hk
  exact (card_le_card hk).trans ((G.neighbors cut y).trans (min_le_min le_rfl h))

theorem all_lists (t : ℕ) (cut : Lists q t l → ℝ) :
    Fits (G.tests cut) (fun K => K.card ≤ min (q / 2^l) (capacity q t l)) :=
  G.fits cut (lists_card q t l).le

end Grid

end
end IntervalSums.Upper.NamedKey.GridFit
