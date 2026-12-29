/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous witnesses over the original layers

A path carries one fixed length index at each cut and in each coordinate.
The entries at cut j are available without knowing the path. Only the
choice of indices uses the path. Both directions use the same index.
-/
namespace IntervalSums.CutPaths
open CutCounters CutLists CutStrideLists Finset

abbrev Choice (C : Type) (n B : ℕ) := C → Fin (n+1) → Fin (2^B)
abbrev Tables (C I : Type) := C → ℕ → List (Pair I)

variable {C I Y : Type} {n B : ℕ}

def read (T : Tables C I) (w : Choice C n B) (c : C) (j : ℕ) : Pair I :=
  let t : Fin (n+1) := ⟨min j n, Nat.lt_succ_of_le (min_le_right ..)⟩
  (T c j).getD (w c t).val (0,0)

private theorem get_index {L : List (Pair I)} {x : Pair I} (h : x ∈ L)
    (hl : L.length = 2^B) : ∃ t : Fin (2^B), L.getD t.val (0,0) = x := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  refine ⟨⟨i, hi.trans_eq hl⟩, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact he

theorem choose_indices {T : Tables C I} {z : C → ℕ → Pair I}
    (ht : ∀ c j, (T c j).length = 2^B) (hz : ∀ c j, z c j ∈ T c j) (n : ℕ) :
    ∃ w : Choice C n B, ∀ c j, j ≤ n → read T w c j = z c j := by
  choose i hi using fun c j => get_index (hz c j) (ht c j)
  refine ⟨fun c t => i c t.val, fun c j hj => ?_⟩
  simpa only [read, min_eq_left hj] using hi c j

private theorem eq_tests (Q : ℕ) (p x y : ℕ → ℕ) (n : ℕ) (h : ∀ j ≤ n, x j = y j) :
    failures Q p x n = failures Q p y n := by
  induction n with
  | zero => simp [failures, h]
  | succ n ih =>
    rw [failures, failures, ih (fun i hi => h i (by omega)), step, step,
      h n (Nat.le_succ n), h (n+1) le_rfl]

theorem same_errors (lev : I → ℕ) (cap : ℕ → ℕ) (a b : I → ℕ) (s r : ℕ → ℕ)
    (i : I) (hab : a i ≤ b i) (hbn : b i ≤ n) {x y : ℕ → Pair I}
    (h : ∀ j ≤ n, x j = y j) :
    strideErrors lev cap a b s r x i = strideErrors lev cap a b s r y i := by
  unfold strideErrors rowFailures
  congr 1
  · apply eq_tests
    intro j hj
    simp only [forward, h (a i+j) (by omega)]
  · apply eq_tests
    intro j _
    simp only [backward, h (b i-j) (by omega)]

noncomputable section

def bits (m d h l : ℕ) (δ : ℝ) :=
  2*2^l * CutCode.rankBits ⌈24 * ((2^l : ℕ) : ℝ) / (δ/d)⌉₊ m h

abbrev Expanded (Y C : Type) (n B : ℕ) := Y × Choice C n B

def tests [Fintype C] (lev : C → I → ℕ) (l : ℕ) (a b : I → ℕ) (R : Y → C → ℕ → ℕ)
    (T : Tables C I) (x : Expanded Y C n B) :=
  CutRead.bad lev l a b (R ∘ Prod.fst) (read T ∘ Prod.snd) x

/-- Coordinatewise guarantees on any fixed tables give a simultaneous
witness on every path. The table construction does not enter the proof. -/
theorem witnesses_of_tables [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    (ω : I → ℝ) {δ : ℝ} (lev : C → I → ℕ)
    (l : ℕ) (a b : I → ℕ) (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (g : ℕ → ℕ) (T : Tables C I)
    (hT : ∀ c, StrideGuarantee n B ω (δ / Fintype.card C) (lev c)
      (fun t => 2^min t l) a b g (fun t => 2^(t-l)) (T c)) :
    (∀ c j, (T c j).length = 2^B) ∧
      (∀ c j, ∀ z ∈ T c j, ∀ i, z.1 i ≤ 2^min (lev c i) l ∧ z.2 i ≤ 2^min (lev c i) l) ∧
      ∀ R : Y → C → ℕ → ℕ, (∀ y c, Nondecreasing (R y c)) → (∀ y c, R y c 0 = 0) →
      (∀ y c j, j < n → R y c (j+1) - R y c j ≤ g (j+1) - g j) →
      ∀ y, ∃ x : Expanded Y C n B, x.1 = y ∧
        CutVector.charge ω (tests lev l a b R T) x ≤ δ * ∑ i, ω i := by
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht : ∀ c j, (T c j).length = 2^B := fun c => (hT c).1
  refine ⟨ht, fun c => (hT c).2.1, ?_⟩
  intro R hr h0 hsize y
  choose z hz he using fun c => (hT c).2.2 (R y c) (hr y c) (h0 y c) (hsize y c)
  obtain ⟨w, hw⟩ := choose_indices ht hz n
  refine ⟨(y,w), rfl, ?_⟩
  unfold CutVector.charge tests CutRead.bad
  simp only [Function.comp_apply, Nat.cast_sum, mul_sum]
  rw [sum_comm, ← mul_sum]
  apply le_trans _ (le_of_eq (show
    ∑ _ : C, δ / (Fintype.card C : ℝ) * (∑ i, ω i) = δ * ∑ i, ω i from by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hc.ne']))
  refine sum_le_sum fun c _ => le_trans ?_ (he c)
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [same_errors _ _ _ _ _ _ _ (hab i) (hbn i) (hw c)]

variable [Fintype I] [Nonempty I] [Fintype C] [Nonempty C] {h : ℕ}

/-- All the local counters are chosen from one collection of tables.
The selection of a low-cost extension uses the path only after the
tables have been fixed. The weights may vanish, even simultaneously. -/
theorem witnesses (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i) {δ : ℝ} (hd : 0 < δ)
    (lev : C → I → ℕ) (l : ℕ) (a b : I → ℕ)
    (hl : ∀ c i, lev c i ≤ h) (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (g : ℕ → ℕ) (hg : StrictMono g) (hg0 : g 0 = 0) :
    let B := bits (Fintype.card I) (Fintype.card C) h l δ
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      (∀ c j, ∀ z ∈ T c j, ∀ i, z.1 i ≤ 2^min (lev c i) l ∧ z.2 i ≤ 2^min (lev c i) l) ∧
      ∀ R : Y → C → ℕ → ℕ, (∀ y c, Nondecreasing (R y c)) → (∀ y c, R y c 0 = 0) →
      (∀ y c j, j < n → R y c (j+1) - R y c j ≤ g (j+1) - g j) →
      ∀ y, ∃ x : Expanded Y C n B, x.1 = y ∧
        CutVector.charge ω (tests lev l a b R T) x ≤ δ * ∑ i, ω i := by
  intro B
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := div_pos hd hc
  choose T hT using fun c => dyadic_lists ω hω hp (lev c) l a b (hl c) hab hbn g hg hg0
  exact ⟨T,witnesses_of_tables ω lev l a b hab hbn g T hT⟩

end
end IntervalSums.CutPaths
