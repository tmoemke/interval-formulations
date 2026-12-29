/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLifetime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting failed updates by distinct extra events

The first position is a, so the initial cut is a-1. An event strictly
before a may pass the rounded test P after that cut. Once the test passes,
it continues to pass while the event stays live. The set of cuts at which
the event contributes an extra unit is therefore an interval. This gives
the entry and exit bound in terms of actual events, independently of their
changing ordinals.
-/

namespace IntervalSums.CutExtra
open Finset CutLifetime CutCounters
noncomputable section

def extras (E : Finset ℕ) (a K : ℕ) (P : ℕ → ℕ → Prop) [∀ v, DecidablePred (P v)]
    (j : ℕ) : Finset ℕ :=
  E.filter fun v => v < a ∧ v ≤ j ∧ ordinal E v j < K ∧ P v j

def ever (E : Finset ℕ) (a K : ℕ) (P : ℕ → ℕ → Prop) [∀ v, DecidablePred (P v)]
    (b : ℕ) : Finset ℕ :=
  (Icc a b).biUnion (extras E a K P)

variable {E : Finset ℕ} {a b j v K : ℕ} {P : ℕ → ℕ → Prop} [∀ v, DecidablePred (P v)]

theorem mem_extras :
    v ∈ extras E a K P j ↔ v ∈ E ∧ v < a ∧ v ≤ j ∧ ordinal E v j < K ∧ P v j :=
  mem_filter

theorem mem_ever :
    v ∈ ever E a K P b ↔ ∃ j, a ≤ j ∧ j ≤ b ∧ v ∈ extras E a K P j := by
  simp only [ever, mem_biUnion, mem_Icc, and_assoc]

theorem ever_subset (E : Finset ℕ) (a K : ℕ) (P : ℕ → ℕ → Prop)
    [∀ v, DecidablePred (P v)] (b : ℕ) : ever E a K P b ⊆ E := by
  intro v hv
  obtain ⟨_,_,_,he⟩ := mem_ever.mp hv
  exact (mem_extras.mp he).1

/-- An event that was ever extra precedes the start and its rounded
threshold still includes that start at the last live cut. -/
theorem ever_last {n : ℕ} (hk : 0 < K) (hb : b ≤ n)
    (hP : ∀ v j j', j ≤ j' → P v j → P v j') (hv : v ∈ ever E a K P b) :
    v ∈ E ∧ v < a ∧ a ≤ lastCut E n K v ∧ P v (lastCut E n K v) := by
  obtain ⟨j,haj,hjb,he⟩ := mem_ever.mp hv
  obtain ⟨hE,hva,hvj,ho,hpj⟩ := mem_extras.mp he
  have hl := (live_through E hvj (hjb.trans hb) hk).mpr ho
  exact ⟨hE,hva,haj.trans hl,hP v j _ hl hpj⟩

/-- Each event contributes on an order-convex subset of the cuts. -/
theorem between {i k : ℕ} (hP : ∀ v j j', j ≤ j' → P v j → P v j')
    (hi : v ∈ extras E a K P i) (hk : v ∈ extras E a K P k)
    (hij : i ≤ j) (hjk : j ≤ k) : v ∈ extras E a K P j := by
  obtain ⟨he,hva,hvi,_,hp⟩ := mem_extras.mp hi
  have ho := (mem_extras.mp hk).2.2.2.1
  exact mem_extras.mpr ⟨he,hva,hvi.trans hij,(ordinal_mono _ _ hjk).trans_lt ho,
    hP _ _ _ hij hp⟩

/-- Only cuts strictly after the initialization count as extra. -/
def cuts (E : Finset ℕ) (a K : ℕ) (P : ℕ → ℕ → Prop) [∀ v, DecidablePred (P v)]
    (b v : ℕ) : Finset ℕ :=
  (Icc a b).filter fun j => v ∈ extras E a K P j

theorem mem_cuts :
    j ∈ cuts E a K P b v ↔ a ≤ j ∧ j ≤ b ∧ v ∈ extras E a K P j := by
  simp only [cuts, mem_filter, mem_Icc, and_assoc]

theorem cuts_nonempty (hv : v ∈ ever E a K P b) : (cuts E a K P b v).Nonempty := by
  obtain ⟨i,hi⟩ := mem_ever.mp hv
  exact ⟨i, mem_cuts.mpr hi⟩

/-- A half-open interval of relative times measured from a-1. -/
def span (E : Finset ℕ) (a K : ℕ) (P : ℕ → ℕ → Prop) [∀ v, DecidablePred (P v)]
    (b v : ℕ) : ℕ × ℕ :=
  let s := cuts E a K P b v
  if h : s.Nonempty then (s.min' h - (a-1), s.max' h - (a-1) + 1) else (0,0)

theorem mem_span (ha : 1 ≤ a) (hP : ∀ v j j', j ≤ j' → P v j → P v j')
    (hv : v ∈ ever E a K P b) (t : ℕ) :
    (span E a K P b v).1 ≤ t ∧ t < (span E a K P b v).2 ↔
      a-1+t ∈ cuts E a K P b v := by
  let s := cuts E a K P b v
  have hs : s.Nonempty := cuts_nonempty hv
  have hmin := mem_cuts.mp (s.min'_mem hs)
  have hmax := mem_cuts.mp (s.max'_mem hs)
  unfold span
  dsimp only
  rw [dif_pos hs]
  change s.min' hs - (a-1) ≤ t ∧ t < s.max' hs - (a-1) + 1 ↔ a-1+t ∈ s
  constructor
  · intro ht
    have hl : s.min' hs ≤ a-1+t := by omega
    have hr : a-1+t ≤ s.max' hs := by omega
    exact mem_cuts.mpr ⟨hmin.1.trans hl,hr.trans hmax.2.1,
      between hP hmin.2.2 hmax.2.2 hl hr⟩
  · intro ht
    have hl := s.min'_le _ ht
    have hr := s.le_max' _ ht
    omega

private theorem extraCount_map (S : Finset ℕ) (f : ℕ → ℕ × ℕ) (t : ℕ) :
    extraCount (S.toList.map f) t = ∑ v ∈ S, CutCounters.present (f v) t := by
  rw [← sum_map_toList]
  induction S.toList with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, extraCount, List.sum_cons, ih]

theorem extraCount_span (ha : 1 ≤ a) (hP : ∀ v j j', j ≤ j' → P v j → P v j')
    (E : Finset ℕ) (K b t : ℕ) :
    extraCount ((ever E a K P b).toList.map (span E a K P b)) t =
      if a ≤ a-1+t ∧ a-1+t ≤ b then (extras E a K P (a-1+t)).card else 0 := by
  rw [extraCount_map]
  let S := (ever E a K P b).filter (fun v => a-1+t ∈ cuts E a K P b v)
  have he : (∑ v ∈ ever E a K P b, CutCounters.present (span E a K P b v) t) = S.card := by
    unfold S
    rw [card_filter]
    refine sum_congr rfl fun v hv => ?_
    simp only [CutCounters.present, mem_span ha hP hv]
  rw [he]
  split
  · next ht =>
      have : S = extras E a K P (a-1+t) := by
        ext v
        simp only [S, mem_filter, mem_cuts, ht.1, ht.2, true_and, and_iff_right_iff_imp]
        exact fun hv => mem_ever.mpr ⟨_,ht.1,ht.2,hv⟩
      rw [this]
  · next ht =>
      have : S = ∅ := by
        ext v
        simp only [S, mem_filter, mem_cuts, notMem_empty, iff_false]
        exact fun hv => ht ⟨hv.2.1,hv.2.2.1⟩
      rw [this, card_empty]

theorem window_diff (E : Finset ℕ) (ha : 1 ≤ a) (hj : a-1 ≤ j) :
    (window E 0 j).card - (window E 0 (a-1)).card = (window E a j).card := by
  rw [← card_sdiff_of_subset (window_mono (Subset.refl E) le_rfl hj)]
  apply congrArg Finset.card
  ext v
  simp only [window, mem_sdiff, mem_filter, Nat.zero_le, true_and]
  by_cases hv : v ∈ E
  · simp only [hv, true_and]
    omega
  · simp [hv]

/-- Every distinct extra event contributes at most two failed tests,
independently of the length of its lifetime and of its rank at any cut. -/
theorem failures_le_ever {X : ℕ → ℕ} (ha : 1 ≤ a) (hab : a-1 ≤ b)
    (hP : ∀ v j j', j ≤ j' → P v j → P v j') (h0 : X (a-1) = 0)
    (hx : ∀ j, a ≤ j → j ≤ b → X j = min K (window E a j).card +
      (extras E a K P j).card)
    (hc : ∀ j, a-1 ≤ j → j ≤ b → X j ≤ K) :
    failures K (forward (a-1) (fun j => (window E 0 j).card))
      (forward (a-1) X) (b-(a-1)) ≤ 2 * (ever E a K P b).card := by
  let ws := (ever E a K P b).toList.map (span E a K P b)
  have he : ws.length = (ever E a K P b).card := by simp [ws]
  have hp : Nondecreasing (fun j => (window E 0 j).card) :=
    fun _ _ h => card_le_card (window_mono (Subset.refl E) le_rfl h)
  rw [← he]
  apply failures_le_twice (forward_mono (a-1) hp)
  · intro t ht
    dsimp only [ws, forward, CutCounters.count, Nat.add_zero]
    rw [extraCount_span ha hP E K b t]
    by_cases h : a ≤ a-1+t
    · have h' : a-1+t ≤ b := by omega
      rw [if_pos ⟨h,h'⟩, window_diff E ha (by omega), hx _ h h']
    · rw [if_neg (fun h' => h h'.1), show a-1+t = a-1 by omega, h0, Nat.sub_self]
      simp
  · exact fun t ht => hc _ (Nat.le_add_right _ t) (by omega)

end
end IntervalSums.CutExtra
