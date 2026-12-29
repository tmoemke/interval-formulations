/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Dependency

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Overlaying compatible partial records

The incident edges and local queries can share slots. Count their union
by the product of the individual budgets, requiring agreement whenever
two pieces specify the same slot. A mask is a witness for coverage and
does not contribute to the number of records.
-/
namespace IntervalSums.Comparison.Adaptive
open Finset Classical
noncomputable section

variable {I D Q A : Type}

/-- Every specified pair belongs to the combined record, and every pair
of the combined record occurs in at least one piece. -/
def Combines (r : Record D Q A) (pieces : I → Record D Q A) : Prop :=
  (∀ i j, pieces i j ≠ none → pieces i j = r j) ∧
  (∀ j, r j ≠ none → ∃ i, pieces i j ≠ none)

theorem Combines.unique {r s : Record D Q A} {pieces : I → Record D Q A}
    (hr : Combines r pieces) (hs : Combines s pieces) : r = s := by
  funext j
  by_cases h : ∃ i, pieces i j ≠ none
  · obtain ⟨i,hi⟩ := h
    exact (hr.1 i j hi).symm.trans (hs.1 i j hi)
  have he : r j = none := by_contra (fun he => h (hr.2 j he))
  have hf : s j = none := by_contra (fun hf => h (hs.2 j hf))
  exact he.trans hf.symm

variable [Fintype I] (U : I → Finset (Record D Q A))

private def compatible :=
  (univ : Finset (∀ i, ↥(U i))).filter fun v => ∃ r, Combines r (fun i => (v i).val)

def overlay : Finset (Record D Q A) :=
  (compatible U).attach.image fun v => (mem_filter.mp v.property).2.choose

theorem overlay_card : (overlay U).card ≤ ∏ i, (U i).card := by
  apply card_image_le.trans
  rw [card_attach]
  apply (card_filter_le _ _).trans
  simp only [card_univ,Fintype.card_pi,Fintype.card_coe,le_rfl]

theorem mem_overlay_iff (r : Record D Q A) :
    r ∈ overlay U ↔ ∃ pieces, (∀ i, pieces i ∈ U i) ∧ Combines r pieces := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact ⟨_,fun i => (v.val i).property,(mem_filter.mp v.property).2.choose_spec⟩
  rintro ⟨pieces,hp,hc⟩
  let v (i : I) : ↥(U i) := ⟨pieces i,hp i⟩
  have hv : v ∈ compatible U := mem_filter.mpr ⟨mem_univ _,r,hc⟩
  exact mem_image.mpr ⟨⟨v,hv⟩,mem_attach _ _,(mem_filter.mp hv).2.choose_spec.unique hc⟩

variable [DecidableEq D]

theorem mem_overlay (r : Record D Q A) (m : I → Finset D)
    (cover : ∀ j, r j ≠ none → ∃ i, j ∈ m i)
    (allowed : ∀ i, (fun j => if j ∈ m i then r j else none) ∈ U i) : r ∈ overlay U := by
  refine (mem_overlay_iff U r).mpr ⟨_,allowed,?_,?_⟩
  · intro i j
    by_cases hj : j ∈ m i <;> simp [hj]
  · intro j hj
    obtain ⟨i,hi⟩ := cover j hj
    exact ⟨i,by simpa only [if_pos hi] using hj⟩

theorem mem_overlay_masks_iff [Fintype D] (r : Record D Q A) :
    r ∈ overlay U ↔ ∃ m : I → Finset D, (∀ j, r j ≠ none → ∃ i, j ∈ m i) ∧
      ∀ i, (fun j => if j ∈ m i then r j else none) ∈ U i := by
  constructor
  · intro h
    obtain ⟨v,hv,hc⟩ := (mem_overlay_iff U r).mp h
    let m (i : I) := univ.filter (fun j => v i j ≠ none)
    refine ⟨m,?_,?_⟩
    · intro j hj
      obtain ⟨i,hi⟩ := hc.2 j hj
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    · intro i
      have he : (fun j => if j ∈ m i then r j else none) = v i := by
        funext j
        by_cases hj : v i j = none
        · simp [m,hj]
        · simp only [m,mem_filter,mem_univ,true_and,if_pos hj]
          exact (hc.1 _ _ hj).symm
      rw [he]
      exact hv i
  · rintro ⟨m,hc,ha⟩
    exact mem_overlay U r m hc ha

theorem record_mem_overlay (f : (D → A) → D → Q) (s : Finset D) (x : D → A)
    (m : I → Finset D) (cover : ∀ j ∈ s, ∃ i, j ∈ m i)
    (allowed : ∀ i, record f (s ∩ m i) x ∈ U i) : record f s x ∈ overlay U := by
  refine mem_overlay U _ m (fun j hj => cover j (by simpa [record] using hj)) ?_
  intro i
  have he : (fun j => if j ∈ m i then record f s x j else none) = record f (s ∩ m i) x := by
    funext j
    by_cases hj : j ∈ m i <;> simp [record,hj]
  rw [he]
  exact allowed i

end
end IntervalSums.Comparison.Adaptive
