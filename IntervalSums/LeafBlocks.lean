/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorBuild

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Consecutive blocks of equal leaf paths

A leaf is identified by its path. If all occurrences of every path are
consecutive, the first occurrence and multiplicity determine its entire
interval of mark indices. Distinct intervals follow the order of the marks.
-/
namespace IntervalSums.Anchor.Subdivision
open Finset

def block (n : ℕ) (p : ℕ → List Bool) (i : ℕ) :=
  (range n).filter (fun j => p j = p i)

def firstIn (n : ℕ) (p : ℕ → List Bool) (i : ℕ) : ℕ :=
  if h : (block n p i).Nonempty then (block n p i).min' h else 0

def Consecutive (n : ℕ) (p : ℕ → List Bool) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → k < n → p i = p k → p i = p j

theorem mem_block (p : ℕ → List Bool) {n i j : ℕ} :
    j ∈ block n p i ↔ j < n ∧ p j = p i := by
  simp [block]

theorem block_pos (p : ℕ → List Bool) {n i : ℕ} (hi : i < n) :
    0 < (block n p i).card :=
  card_pos.mpr ⟨i,(mem_block p).mpr ⟨hi,rfl⟩⟩

theorem block_same (n : ℕ) (p : ℕ → List Bool) {i j : ℕ} (he : p i = p j) :
    block n p i = block n p j ∧ firstIn n p i = firstIn n p j := by
  have hb : block n p i = block n p j := by simp only [block,he]
  exact ⟨hb,by simp only [firstIn,hb]⟩

theorem block_eq (p : ℕ → List Bool) {n : ℕ} (h : Consecutive n p) {i : ℕ} (hi : i < n) :
    block n p i = Ico (firstIn n p i) (firstIn n p i + (block n p i).card) := by
  have hb := card_pos.mp (block_pos p hi)
  let l := (block n p i).min' hb
  let r := (block n p i).max' hb
  have hl : l ∈ block n p i := min'_mem _ _
  have hr : r ∈ block n p i := max'_mem _ _
  have hlr : l ≤ r := min'_le _ _ hr
  have he : block n p i = Ico l (r+1) := by
    ext j
    rw [mem_Ico]
    constructor
    · intro hj
      exact ⟨min'_le _ j hj,Nat.lt_succ_of_le (le_max' _ j hj)⟩
    rintro ⟨hj,hj'⟩
    have ha := ((mem_block p).mp hl).2
    have ⟨hn,hc⟩ := (mem_block p).mp hr
    have hp := h l j r hj (Nat.le_of_lt_succ hj') hn (ha.trans hc.symm)
    exact (mem_block p).mpr ⟨by omega,hp.symm.trans ha⟩
  have hm : (block n p i).card = r + 1 - l := by rw [he,Nat.card_Ico]
  rw [firstIn,dif_pos hb,hm]
  change block n p i = Ico l (l + (r+1-l))
  rwa [Nat.add_sub_of_le (by omega : l ≤ r+1)]

theorem block_contains (p : ℕ → List Bool) {n : ℕ} (h : Consecutive n p) {i : ℕ}
    (hi : i < n) : firstIn n p i ≤ i ∧ i < firstIn n p i + (block n p i).card := by
  have hm : i ∈ block n p i := (mem_block p).mpr ⟨hi,rfl⟩
  rw [block_eq p h hi,mem_Ico] at hm
  exact hm

theorem block_end (p : ℕ → List Bool) {n : ℕ} (h : Consecutive n p) {i : ℕ}
    (hi : i < n) : firstIn n p i + (block n p i).card ≤ n := by
  by_contra! hn
  have hl := (block_contains p h hi).1
  have hm : n ∈ block n p i := by
    rw [block_eq p h hi,mem_Ico]
    exact ⟨hl.trans hi.le,hn⟩
  exact lt_irrefl n ((mem_block p).mp hm).1

theorem block_before (p : ℕ → List Bool) {n : ℕ} (h : Consecutive n p) {i j : ℕ}
    (hij : i < j) (hj : j < n) (hne : p i ≠ p j) :
    firstIn n p i + (block n p i).card ≤ firstIn n p j := by
  have hi := hij.trans hj
  have hl := (block_contains p h hi).1
  have hm : firstIn n p j ∈ block n p j := by
    have hp := block_pos p hj
    rw [block_eq p h hj,mem_Ico]
    exact ⟨le_rfl,by omega⟩
  have he := ((mem_block p).mp hm).2
  have hlt : i < firstIn n p j := by
    by_contra! hle
    exact hne ((h _ _ _ hle hij.le hj he).symm.trans he)
  by_contra! hn
  have hm' : firstIn n p j ∈ block n p i := by
    rw [block_eq p h hi,mem_Ico]
    exact ⟨hl.trans hlt.le,hn⟩
  exact hne (((mem_block p).mp hm').2.symm.trans he)

end IntervalSums.Anchor.Subdivision
