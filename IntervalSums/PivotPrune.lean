/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restricting a pivot search without changing names

An incident edge may retain fewer pivots than a tuple. For the common
names, all strict ancestors are retained. The searches therefore agree
on lengths, midpoints, and final answers. Counting uses a pruned tree,
but the names in the LP are always those of the original tree.
-/

namespace IntervalSums.Anchor.Search.Requests
open Finset Classical
noncomputable section

variable (x : Requests) {R m s b : ℕ}

theorem ancestor_trans {o i j k : ℕ} (hj : x.ancestor o i j) (hk : x.ancestor o j k) :
    x.ancestor o i k := by
  induction x generalizing o with
  | empty => exact False.elim hj
  | pivot t a b ha hb =>
    obtain ⟨h0,h1|h1⟩ := hj
    · have h2 : o < j := hk.1
      omega
    obtain ⟨_,h2|h2⟩ := hk
    · exact ⟨h0,Or.inl h2⟩
    refine ⟨h0,Or.inr ?_⟩
    by_cases h : i < o+1+a.size
    · rw [if_pos h] at h1 ⊢
      rw [if_pos ((a.ancestor_lt h1).trans h)] at h2
      exact ha h1 h2
    · rw [if_neg h] at h1 ⊢
      rw [if_neg (not_lt.mpr (b.ancestor_ge h1))] at h2
      exact hb h1 h2

/-- Preorder names selected directly or required as strict ancestors. -/
def kept (K : Finset (Fin x.size)) : Finset (Fin x.size) :=
  univ.filter (fun i => ∃ j ∈ K, i = j ∨ x.prior j i)

theorem mem_kept {K : Finset (Fin x.size)} {i : Fin x.size} :
    i ∈ x.kept K ↔ ∃ j ∈ K, i = j ∨ x.prior j i := by simp [kept]

theorem subset_kept (K : Finset (Fin x.size)) : K ⊆ x.kept K :=
  fun i hi => x.mem_kept.mpr ⟨i,hi,Or.inl rfl⟩

theorem kept_mono {K L : Finset (Fin x.size)} (h : K ⊆ L) : x.kept K ⊆ x.kept L := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := x.mem_kept.mp hi
  exact x.mem_kept.mpr ⟨j,h hj,hij⟩

theorem kept_closed (K : Finset (Fin x.size)) (i : Fin x.size) (hi : i ∈ x.kept K)
    (j : Fin x.size) (hj : x.prior i j) : j ∈ x.kept K := by
  obtain ⟨k,hk,hik⟩ := x.mem_kept.mp hi
  refine x.mem_kept.mpr ⟨k,hk,Or.inr ?_⟩
  rcases hik with rfl|hik
  · exact hj
  · exact x.ancestor_trans hik hj

/-- Walk lengths at the original names, zero off the retained set. -/
def selected (l h : ℕ) (K : Finset (Fin x.size)) (f : Answers x.size R) (i : Fin x.size) :=
  if i ∈ x.kept K then x.lengths l h f i else 0

theorem selected_past (l h : ℕ) (K : Finset (Fin x.size)) (f g : Answers x.size R)
    (i : Fin x.size) (he : ∀ j, x.prior i j → ∀ r, f (j,r) = g (j,r)) :
    x.selected l h K f i = x.selected l h K g i := by
  simp only [selected,x.lengths_past l h f g i he]

/-- On the edge retaining K, two incident families L and M may differ in
their unrelated branches. No agreement on answers there is required. -/
theorem shared {K L M : Finset (Fin x.size)} (hL : x.kept K ⊆ x.kept L)
    (hM : x.kept K ⊆ x.kept M) (l h : ℕ) (f g : Answers x.size R)
    (he : ∀ j ∈ x.kept K, ∀ r, f (j,r) = g (j,r)) (i : Fin x.size) (hi : i ∈ x.kept K) :
    x.selected l h L f i = x.selected l h M g i ∧
    (∀ r, x.midpoint l h f (i,r) = x.midpoint l h g (i,r)) ∧
    x.bin l h f i = x.bin l h g i := by
  have hp := fun j hj => he j (x.kept_closed K i hi j hj)
  refine ⟨?_,?_,?_⟩
  · simp only [selected,if_pos (hL hi),if_pos (hM hi),x.lengths_past l h f g i hp]
  · intro r
    apply midpoint_past
    rintro ⟨j,k⟩ (hj|⟨hj,_⟩)
    · exact hp j hj k
    · change j = i at hj
      rw [hj]
      exact he i hi k
  · have hs : extend f i = extend g i := by
      funext k
      by_cases hk : k < R
      · simp only [extend,dif_pos i.isLt,dif_pos hk]
        exact he i hi ⟨k,hk⟩
      · simp [extend,hk]
    simp only [bin,x.span_past l h f g i hp,hs]

private def meets (K : Finset ℕ) (o : ℕ) := ∃ i ∈ K, o ≤ i ∧ i < o+x.size

private def retain (K : Finset ℕ) (o i : ℕ) :=
  ∃ j ∈ K, o ≤ j ∧ j < o+x.size ∧ (i = j ∨ x.ancestor o j i)

private theorem retain_root (t : ℕ → Bool) (a b : Requests) (K : Finset ℕ) (o : ℕ) :
    (pivot t a b).retain K o o ↔ (pivot t a b).meets K o := by
  constructor
  · rintro ⟨j,hj,h0,h1,_⟩
    exact ⟨j,hj,h0,h1⟩
  · rintro ⟨j,hj,h0,h1⟩
    refine ⟨j,hj,h0,h1,?_⟩
    rcases h0.eq_or_lt with he|hl
    · exact Or.inl he
    · exact Or.inr ⟨hl,Or.inl rfl⟩

private theorem retain_left (t : ℕ → Bool) (a b : Requests) (K : Finset ℕ) {o i : ℕ}
    (hi : o < i) (hi' : i < o+1+a.size) :
    (pivot t a b).retain K o i ↔ a.retain K (o+1) i := by
  simp only [retain,size]
  constructor
  · rintro ⟨j,hj,h0,h1,he|⟨_,he|he⟩⟩
    · exact ⟨j,hj,by omega,by omega,Or.inl he⟩
    · omega
    split at he
    · exact ⟨j,hj,by omega,by omega,Or.inr he⟩
    · have := b.ancestor_ge he
      omega
  · rintro ⟨j,hj,h0,h1,he|he⟩
    · exact ⟨j,hj,by omega,by omega,Or.inl he⟩
    · exact ⟨j,hj,by omega,by omega,Or.inr ⟨h0,Or.inr (by rwa [if_pos h1])⟩⟩

private theorem retain_right (t : ℕ → Bool) (a b : Requests) (K : Finset ℕ) {o i : ℕ}
    (hi : o+1+a.size ≤ i) :
    (pivot t a b).retain K o i ↔ b.retain K (o+1+a.size) i := by
  simp only [retain,size]
  constructor
  · rintro ⟨j,hj,h0,h1,he|⟨_,he|he⟩⟩
    · exact ⟨j,hj,by omega,by omega,Or.inl he⟩
    · omega
    split at he
    · have := a.ancestor_lt he
      omega
    · exact ⟨j,hj,by omega,by omega,Or.inr he⟩
  · rintro ⟨j,hj,h0,h1,he|he⟩
    · exact ⟨j,hj,by omega,by omega,Or.inl he⟩
    · exact ⟨j,hj,by omega,by omega,Or.inr ⟨by omega,Or.inr (by rwa [if_neg (not_lt.mpr h0)])⟩⟩

private def prune : Requests → Finset ℕ → Feedback → ℕ → ℕ → ℕ → Requests
  | .empty, _, _, _, _, _ => .empty
  | .pivot t a b, K, f, o, l, h =>
    if (pivot t a b).meets K o then
      let p := result (f o) l h
      .pivot (fun j => decide (p ≤ j)) (a.prune K f (o+1) l p)
        (b.prune K f (o+1+a.size) p h)
    else .empty

private theorem prune_height (K : Finset ℕ) (f : Feedback) (o l h : ℕ) :
    (x.prune K f o l h).height ≤ x.height := by
  induction x generalizing o l h with
  | empty => exact le_rfl
  | pivot t a b ha hb =>
    rw [prune]
    split
    · exact Nat.succ_le_succ (max_le_max (ha _ _ _) (hb _ _ _))
    exact Nat.zero_le _

private theorem prune_ends (K : Finset ℕ) (f : Feedback) (o l h : ℕ)
    (S : Finset ℕ) (hs : ∀ i ∈ K, o ≤ i → i < o+x.size → i ∈ S) :
    (x.prune K f o l h).ends ≤ S.card := by
  induction x generalizing o l h S with
  | empty => exact Nat.zero_le _
  | pivot t a b ha hb =>
    rw [prune]
    split
    · rename_i hc
      obtain ⟨j,hj,h0,h1⟩ := hc
      apply max_le (card_pos.mpr ⟨j,hs j hj h0 h1⟩)
      simp only [size] at hs
      let v := fun i : ℕ => i < o+1+a.size
      have hleft := ha (o+1) l (result (f o) l h) (S.filter v)
        (fun i hi hi' hi'' => mem_filter.mpr ⟨hs i hi (by omega) (by omega),hi''⟩)
      have hright := hb (o+1+a.size) (result (f o) l h) h (S.filter (fun i => ¬ v i))
        (fun i hi hi' hi'' => mem_filter.mpr ⟨hs i hi (by omega) (by omega),not_lt.mpr hi'⟩)
      exact (Nat.add_le_add hleft hright).trans_eq (card_filter_add_card_filter_not _)
    · exact Nat.zero_le _

/-- A charge determined by the inherited interval. Use unit charges to
count names, or the ceiling logarithm to count comparison walks. -/
private def charge (g : ℕ × ℕ → ℕ) : Requests → ℕ → ℕ → ℕ
  | .empty, _, _ => 0
  | .pivot t a b, l, h =>
    let p := answer t l h
    g (l,h) + (charge g a l p + charge g b p h)

private theorem charge_cost (l h : ℕ) : charge cost x l h = x.walkCount l h := by
  induction x generalizing l h <;> simp [charge,cost,walkCount, *]

private theorem charge_one (l h : ℕ) : charge (fun _ => 1) x l h = x.size := by
  induction x generalizing l h <;> simp [charge,size, *]
  omega

private theorem sum_charge (g : ℕ × ℕ → ℕ) (K : Finset ℕ) (f : Feedback)
    (o : ℕ) {l h : ℕ} (hl : l ≤ h) :
    (∑ i ∈ range x.size, if x.retain K o (o+i) then g (x.window f o l h (o+i)) else 0) =
      charge g (x.prune K f o l h) l h := by
  induction x generalizing o l h with
  | empty => simp [size,prune,charge]
  | pivot t a b ha hb =>
    by_cases hc : (pivot t a b).meets K o
    · let p := result (f o) l h
      have hp : l ≤ p ∧ p ≤ h := result_bounds _ hl
      rw [prune,if_pos hc,size,sum_range_succ',sum_range_add]
      simp only [charge,realized_answer _ hl]
      rw [← ha (o+1) hp.1, ← hb (o+1+a.size) hp.2, Nat.add_comm]
      congr 1
      · simp [retain_root,hc,window]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        have h1 : o < o+1+i := by omega
        have h2 : o+1+i < o+1+a.size := by omega
        simp only [show o+(i+1) = o+1+i by omega, retain_left _ _ _ _ h1 h2,
          window,if_pos h1,if_pos h2,p]
      · refine sum_congr rfl fun i _ => ?_
        have h1 : o < o+1+a.size+i := by omega
        have h2 : o+1+a.size ≤ o+1+a.size+i := by omega
        simp only [show o+(a.size+i+1) = o+1+a.size+i by omega, retain_right _ _ _ _ h2,
          window,if_pos h1,if_neg (not_lt.mpr h2),p]
    · have hnone (j : ℕ) : ¬ (pivot t a b).retain K o j := by
        rintro ⟨i,hi,h0,h1,_⟩
        exact hc ⟨i,hi,h0,h1⟩
      simp only [prune,if_neg hc,charge,if_neg (hnone _),sum_const_zero]

private theorem charge_kept (g : ℕ × ℕ → ℕ) (K : Finset (Fin x.size)) (f : Answers x.size R)
    {l h : ℕ} (hl : l ≤ h) :
    (∑ i ∈ x.kept K, g (x.spanAt l h f i)) =
      charge g (x.prune (K.image Fin.val) (extend f) 0 l h) l h := by
  rw [← x.sum_charge _ _ _ _ hl]
  let F (i : ℕ) := if x.retain (K.image Fin.val) 0 i then
      g (x.window (extend f) 0 l h i) else 0
  simp only [Nat.zero_add]
  change _ = ∑ i ∈ range x.size, F i
  rw [← Fin.sum_univ_eq_sum_range F x.size,kept,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have he : x.retain (K.image Fin.val) 0 i ↔ ∃ j ∈ K, i = j ∨ x.prior j i := by
    constructor
    · rintro ⟨j,hj,h0,h1,hij⟩
      obtain ⟨j,hmem,rfl⟩ := mem_image.mp hj
      exact ⟨j,hmem,hij.imp_left Fin.ext⟩
    · rintro ⟨j,hj,hij⟩
      exact ⟨j,mem_image_of_mem _ hj,Nat.zero_le _,by simp,
        hij.imp_left (congrArg Fin.val)⟩
  simp only [F,spanAt,he]

/-- Every subset of at most s pivots requires at most s(b+2) names
including its ancestors. The bound is independent of the other branches. -/
theorem kept_bound (K : Finset (Fin x.size)) (hm : x.height ≤ m)
    (hs : K.card ≤ s) (hs' : 0 < s) (hb : 2^m ≤ s*2^b) :
    (x.kept K).card ≤ s*(b+2) := by
  let f : Answers x.size 0 := fun _ _ => false
  let y := x.prune (K.image Fin.val) (extend f) 0 0 0
  have he : y.ends ≤ s :=
    (x.prune_ends _ _ _ _ _ (K.image Fin.val) (fun _ hi _ _ => hi)).trans
      (card_image_le.trans hs)
  have hy : y.height ≤ m := (x.prune_height ..).trans hm
  have h1 : (x.kept K).card = y.size := by
    simpa [charge_one,y] using x.charge_kept (fun _ => 1) K f (le_refl 0)
  rw [h1,← y.output_size 0 0]
  exact y.length_le hy (le_refl 0) he hs' hb

/-- The budget for a subfamily counts the selected pivots before adding
ancestors. All lengths are evaluated in the original, unpruned tree. -/
theorem selected_bound (K : Finset (Fin x.size)) (f : Answers x.size R)
    {l h : ℕ} (hm : x.height ≤ m) (hl : l ≤ h) (hh : h-l ≤ 2^m)
    (hs : K.card ≤ s) (hs' : 0 < s) (hb : 2^m ≤ s*2^b) :
    (∑ i, x.selected l h K f i) ≤ s*(b+2)^2 := by
  let y := x.prune (K.image Fin.val) (extend f) 0 l h
  have he : y.ends ≤ s :=
    (x.prune_ends _ _ _ _ _ (K.image Fin.val) (fun _ hi _ _ => hi)).trans
      (card_image_le.trans hs)
  have hy : y.height ≤ m := (x.prune_height ..).trans hm
  simp only [selected,lengths,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [x.charge_kept _ K f hl,charge_cost]
  exact y.walks_le hy hl hh he hs' hb

end
end IntervalSums.Anchor.Search.Requests
