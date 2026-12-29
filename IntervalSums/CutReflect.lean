/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLifetime
public import IntervalSums.CutGroups

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reflection of the counters in Theorem 7

An event in position v moves to position n+1-v. The corresponding cut j
moves to n-j. In particular the reflected prefix through n-j counts the
original suffix strictly after j. This construction keeps the original
event sets even when their selection used a stride from the left.
-/

namespace IntervalSums.CutReflect
open Finset CutLifetime CutCounters

variable {E F : Finset ℕ} {a b j n : ℕ}

def p (E : Finset ℕ) (j : ℕ) := (window E 0 j).card

def flip (n : ℕ) (E : Finset ℕ) := E.image (fun v => n+1-v)

theorem p_mono (E : Finset ℕ) : Nondecreasing (p E) :=
  fun _ _ h => card_le_card (window_mono (Subset.refl _) le_rfl h)

theorem flip_subset (n : ℕ) (h : E ⊆ F) : flip n E ⊆ flip n F :=
  image_subset_image h

theorem flip_bounds (he : ∀ v ∈ E, 1 ≤ v ∧ v ≤ n) :
    ∀ v ∈ flip n E, 1 ≤ v ∧ v ≤ n := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have := he x hx
  omega

theorem flip_flip (he : ∀ v ∈ E, 1 ≤ v ∧ v ≤ n) : flip n (flip n E) = E := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have := he u hu
    rwa [show n+1-(n+1-u) = u by omega]
  · intro hx
    have := he x hx
    exact mem_image.mpr ⟨n+1-x,mem_image.mpr ⟨x,hx,rfl⟩,by omega⟩

theorem p_flip (he : ∀ v ∈ E, 1 ≤ v ∧ v ≤ n) (hj : j ≤ n) :
    p (flip n E) (n-j) = p E n - p E j := by
  have hsub : window E 0 j ⊆ window E 0 n :=
    window_mono (Subset.refl _) le_rfl hj
  have hs : window (flip n E) 0 (n-j) =
      (window E 0 n \ window E 0 j).image (fun v => n+1-v) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hm,_,hl⟩ := mem_filter.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      refine mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨hv,Nat.zero_le _,(he v hv).2⟩,?_⟩,rfl⟩
      intro h
      have := (mem_filter.mp h).2.2
      omega
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨hv',hs⟩ := mem_sdiff.mp hv
      have hvE := (mem_filter.mp hv').1
      have hgt : j < v := lt_of_not_ge fun h => hs (mem_filter.mpr ⟨hvE,Nat.zero_le _,h⟩)
      exact mem_filter.mpr ⟨mem_image.mpr ⟨v,hvE,rfl⟩,Nat.zero_le _,by omega⟩
  unfold p
  rw [hs,card_image_of_injOn,card_sdiff_of_subset hsub]
  intro x hx y hy heq
  change n+1-x = n+1-y at heq
  have hx' := (mem_filter.mp (mem_sdiff.mp hx).1).2.2
  have hy' := (mem_filter.mp (mem_sdiff.mp hy).1).2.2
  omega

/-- On every reflected step the difference of the prefix counts is the
original increment. The reflected prefix can have a nonzero offset at n-b. -/
theorem flip_step (he : ∀ v ∈ E, 1 ≤ v ∧ v ≤ n) (hbn : b ≤ n) (hj : j < b) :
    forward (n-b) (p (flip n E)) (j+1) - forward (n-b) (p (flip n E)) j =
      reflected b (p E) (j+1) - reflected b (p E) j := by
  rw [reflected_step (p_mono E), forward, forward,
    show n-b+(j+1) = n-(b-(j+1)) by omega, show n-b+j = n-(b-j) by omega,
    p_flip he (by omega), p_flip he (by omega)]
  have := p_mono E (show b-j ≤ n by omega)
  omega

theorem backward_failures (K : ℕ) (B : ℕ → ℕ)
    (he : ∀ v ∈ E, 1 ≤ v ∧ v ≤ n) (hbn : b ≤ n) (hj : j ≤ b) :
    failures K (reflected b (p E)) (backward b (fun x => B (n-x))) j =
      failures K (forward (n-b) (p (flip n E))) (forward (n-b) B) j := by
  have eq (t : ℕ) (ht : t ≤ b) :
      backward b (fun x => B (n-x)) t = forward (n-b) B t := by
    simp only [backward,forward]
    congr 1
    omega
  induction j with
  | zero => rw [failures,failures,eq 0 hj]
  | succ j ih =>
    rw [failures, failures, ih (by omega), eq (j+1) hj, step, step,
      eq j (by omega), flip_step he hbn hj]

/-- Reflection preserves every failure, including the terminal test. -/
theorem rowFailures_flip (K : ℕ) (A B : ℕ → ℕ)
    (he : ∀ v ∈ E, 1 ≤ v ∧ v ≤ n) (hab : a ≤ b) (hbn : b ≤ n) :
    rowFailures K (p E) A (fun j => B (n-j)) a b =
      failures K (forward a (p E)) (forward a A) (b-a) +
      failures K (forward (n-b) (p (flip n E))) (forward (n-b) B) ((n-a)-(n-b)) := by
  rw [rowFailures, backward_failures K B he hbn (Nat.sub_le b a),
    show (n-a)-(n-b) = b-a by omega]

/-! ## Converting finite event streams -/

def asFinset (n : ℕ) (e : ℕ → Bool) :=
  (range (n+1)).filter (fun v => 1 ≤ v ∧ e v = true)

theorem mem_asFinset {v : ℕ} {e : ℕ → Bool} :
    v ∈ asFinset n e ↔ 1 ≤ v ∧ v ≤ n ∧ e v = true := by
  simp only [asFinset,mem_filter,mem_range,Nat.lt_succ_iff]
  tauto

theorem asFinset_bounds (n : ℕ) (e : ℕ → Bool) :
    ∀ v ∈ asFinset n e, 1 ≤ v ∧ v ≤ n :=
  fun _ hv => ⟨(mem_asFinset.mp hv).1,(mem_asFinset.mp hv).2.1⟩

theorem asFinset_subset (n : ℕ) {e f : ℕ → Bool}
    (h : ∀ v, e v = true → f v = true) : asFinset n e ⊆ asFinset n f := by
  intro v hv
  obtain ⟨ha,hb,hv⟩ := mem_asFinset.mp hv
  exact mem_asFinset.mpr ⟨ha,hb,h _ hv⟩

theorem p_asFinset (e : ℕ → Bool) (hj : j ≤ n) :
    p (asFinset n e) j = prefixCount e j := by
  unfold p
  induction j with
  | zero =>
    have h : window (asFinset n e) 0 0 = ∅ := by
      ext v
      simp only [window, mem_filter, mem_asFinset, notMem_empty, iff_false]
      omega
    rw [h,card_empty,prefixCount]
  | succ j ih =>
    rw [prefixCount, ← ih (by omega)]
    cases he : e (j+1) with
    | false =>
      have h : window (asFinset n e) 0 (j+1) = window (asFinset n e) 0 j := by
        ext v
        simp only [window,mem_filter,mem_asFinset]
        by_cases hv : v = j+1
        · simp [hv,he]
        · rw [show v ≤ j+1 ↔ v ≤ j by omega]
      rw [h,Bool.toNat_false,Nat.add_zero]
    | true =>
      have h : window (asFinset n e) 0 (j+1) =
          insert (j+1) (window (asFinset n e) 0 j) := by
        ext v
        simp only [window,mem_filter,mem_asFinset,mem_insert]
        by_cases hv : v = j+1
        · simp [hv,he,hj]
        · rw [show v ≤ j+1 ↔ v ≤ j by omega,or_iff_right hv]
      rw [h,card_insert_of_notMem (by simp [window]), Bool.toNat_true]

/-- At each level use precisely the slots that the stride requires. -/
def strideEvents (g r : ℕ → ℕ) (n s : ℕ) : Finset ℕ :=
  asFinset (g n) (CutGroups.slots g (fun j => r (j+1) / s - r j / s) n)

theorem strideEvents_subset (g r : ℕ → ℕ) (n : ℕ) {s t : ℕ} (h : s ∣ t) :
    strideEvents g r n t ⊆ strideEvents g r n s :=
  asFinset_subset _ (CutGroups.stride_slots_nested g r h n)

theorem strideEvents_bounds (g r : ℕ → ℕ) (n s : ℕ) :
    ∀ v ∈ strideEvents g r n s, 1 ≤ v ∧ v ≤ g n :=
  asFinset_bounds _ _

/-- The two directions on the very same finite set already account for
all failures seen by the projected counters on the original layers. -/
theorem strideFailures {g r A B : ℕ → ℕ} {K : ℕ}
    (hg : Nondecreasing g) (hg0 : g 0 = 0)
    (hr : Nondecreasing r) (hr0 : r 0 = 0)
    (hsize : ∀ j < n, r (j+1) - r j ≤ g (j+1) - g j) (s : ℕ)
    (hab : a ≤ b) (hbn : b ≤ n)
    (hcap : ∀ j, a ≤ j → j ≤ b → A (g j) ≤ K ∧ B (g j) ≤ K) :
    rowFailures K (fun j => r j / s) (A ∘ g) (B ∘ g) a b ≤
      rowFailures K (p (strideEvents g r n s)) A B (g a) (g b) := by
  apply le_trans (CutGroups.stride_rowFailures hg hg0 hr hr0 hsize s hab hbn hcap)
  apply le_of_eq
  exact CutGroups.rowFailures_congr (hg hab)
    (fun _ _ hj => (p_asFinset _ (hj.trans (hg hbn))).symm)

end IntervalSums.CutReflect
