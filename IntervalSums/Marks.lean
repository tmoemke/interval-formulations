/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Threshold marks for a block of cumulative ranks

The natural number representing a physical mark is its position **plus one**.
Thus a mark just before cut zero is stored as zero, and an empty maximum
in a block starting at `lo` is stored as `lo`. A test at cut `t` is `mark ≤ t`.
Only the final rank estimate needs real arithmetic.
-/

namespace IntervalSums.Marks

/-- In the half-open physical interval `[l,u)`, find the last cut with rank
below `z`, storing the answer plus one. This simple scan specifies the result
that a verification path has to return. -/
def boundary (r : ℕ → ℕ) (l z : ℕ) : ℕ → ℕ
  | 0 => l
  | u + 1 => if l ≤ u ∧ r u < z then u + 1 else boundary r l z u

theorem boundary_le_iff {r : ℕ → ℕ} {l z u t : ℕ} :
    boundary r l z u ≤ t ↔ l ≤ t ∧ ∀ j, l ≤ j → j < u → r j < z → j < t := by
  induction u with
  | zero => simp [boundary]
  | succ u ih =>
    rw [boundary]
    split
    · rename_i h
      constructor
      · intro hut
        exact ⟨by omega, fun j _ _ _ => by omega⟩
      · intro ht
        exact ht.2 u h.1 (by omega) h.2
    · rename_i h
      rw [ih]
      constructor
      · intro ht
        refine ⟨ht.1, fun j hj hju hjz => ?_⟩
        by_cases he : j = u
        · subst j
          exact (h ⟨hj, hjz⟩).elim
        · exact ht.2 j hj (by omega) hjz
      · exact fun ht => ⟨ht.1, fun j hj hju => ht.2 j hj (by omega)⟩

theorem boundary_bounds {r : ℕ → ℕ} {l z u : ℕ} (h : l ≤ u) :
    l ≤ boundary r l z u ∧ boundary r l z u ≤ u :=
  ⟨(boundary_le_iff.mp (Nat.le_refl (boundary r l z u))).1,
   boundary_le_iff.mpr ⟨h, fun _ _ hju _ => hju⟩⟩

theorem boundary_eq {r : ℕ → ℕ} {l z u c : ℕ}
    (hl : l ≤ c) (hu : c ≤ u)
    (hs : ∀ j, l ≤ j → j < u → (r j < z ↔ j < c)) :
    boundary r l z u = c := by
  apply Nat.le_antisymm
  · exact boundary_le_iff.mpr ⟨hl, fun j hj hju => (hs j hj hju).mp⟩
  · have hb := boundary_le_iff.mp (Nat.le_refl (boundary r l z u))
    by_cases h : boundary r l z u < c
    · have hbu := Nat.lt_of_lt_of_le h hu
      exact (Nat.lt_irrefl _ (hb.2 _ hb.1 hbu ((hs _ hb.1 hbu).mpr h))).elim
    · exact Nat.not_lt.mp h

/-- Ceiling of the quotient of two natural numbers for positive `q`. -/
def ceilDiv (n q : ℕ) : ℕ := (n + q - 1) / q

theorem ceilDiv_le_iff {n q t : ℕ} (hq : 0 < q) :
    ceilDiv n q ≤ t ↔ n ≤ q * t := by
  unfold ceilDiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hq, Nat.succ_mul, Nat.mul_comm t q]
  omega

/-- A nonempty block of cuts with local monotonicity and a half-open rank interval.
There are no restrictions on ranks outside the block. -/
structure Block where
  rank : ℕ → ℕ
  lo : ℕ
  hi : ℕ
  origin : ℕ
  width : ℕ
  nonempty : lo ≤ hi
  mono : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → rank i ≤ rank j
  bounds : ∀ t, lo ≤ t → t ≤ hi → origin ≤ rank t ∧ rank t < origin + width

/-- Count how many of the first `n` marks precede the cut. Equal marks have
separate indices and contribute with their full multiplicity. -/
def before (f : ℕ → ℕ) (t n : ℕ) : ℕ :=
  ((List.range n).filter (fun i => decide (f i ≤ t))).length

private theorem before_succ (f : ℕ → ℕ) (t n : ℕ) :
    before f t (n+1) = before f t n + if f n ≤ t then 1 else 0 := by
  by_cases h : f n ≤ t <;> simp [before, List.range_succ, List.filter_append, h]

theorem before_eq {f : ℕ → ℕ} {t m n : ℕ}
    (h : ∀ i < n, f i ≤ t ↔ i < m) : before f t n = min n m := by
  induction n with
  | zero => simp [before]
  | succ n ih =>
    rw [before_succ, ih (fun i hi => h i (by omega))]
    have := h n (by omega)
    split <;> omega

namespace Block

variable (B : Block)

theorem width_pos : 0 < B.width := by
  have := B.bounds B.lo (Nat.le_refl _) B.nonempty
  omega

/-- The ceiling is exact for comparisons with integer ranks. -/
def threshold (q ν : ℕ) : ℕ := B.origin + ceilDiv (ν * B.width) q

/-- One formula includes the two endpoint marks. -/
def mark (q ν : ℕ) : ℕ := boundary B.rank B.lo (B.threshold q ν) (B.hi+1)

def count (q t : ℕ) : ℕ := before (B.mark q) t (q+1)

theorem mark_bounds (q ν : ℕ) : B.lo ≤ B.mark q ν ∧ B.mark q ν ≤ B.hi + 1 :=
  boundary_bounds (Nat.le_succ_of_le B.nonempty)

theorem mark_mono {q μ ν : ℕ} (hq : 0 < q) (h : μ ≤ ν) : B.mark q μ ≤ B.mark q ν := by
  have hz : B.threshold q μ ≤ B.threshold q ν := by
    apply Nat.add_le_add_left
    exact (ceilDiv_le_iff hq).mpr (Nat.le_trans (Nat.mul_le_mul_right _ h)
      ((ceilDiv_le_iff hq).mp (Nat.le_refl _)))
  unfold mark
  have hb := boundary_le_iff.mp (Nat.le_refl (boundary B.rank B.lo (B.threshold q ν) (B.hi+1)))
  exact boundary_le_iff.mpr ⟨hb.1, fun j hj hju hjz => hb.2 j hj hju (Nat.lt_of_lt_of_le hjz hz)⟩

theorem mark_le_iff {q ν t : ℕ} (hq : 0 < q) (ht : B.lo ≤ t ∧ t ≤ B.hi) :
    B.mark q ν ≤ t ↔ ν * B.width ≤ q * (B.rank t - B.origin) := by
  have hr := B.bounds t ht.1 ht.2
  rw [← ceilDiv_le_iff hq]
  unfold mark threshold
  rw [boundary_le_iff]
  constructor
  · intro hb
    by_cases h : B.rank t < B.origin + ceilDiv (ν * B.width) q
    · exact (Nat.lt_irrefl _ (hb.2 t ht.1 (by omega) h)).elim
    · omega
  · intro hc
    refine ⟨ht.1, fun j hj hju hjz => ?_⟩
    by_cases h : t ≤ j
    · have := B.mono t j ht.1 h (by omega)
      omega
    · omega

theorem mark_zero {q : ℕ} (hq : 0 < q) : B.mark q 0 = B.lo := by
  apply Nat.le_antisymm _ (B.mark_bounds q 0).1
  rw [B.mark_le_iff hq ⟨Nat.le_refl _, B.nonempty⟩, Nat.zero_mul]
  exact Nat.zero_le _

theorem mark_last {q : ℕ} (hq : 0 < q) : B.mark q q = B.hi + 1 := by
  apply Nat.le_antisymm (B.mark_bounds q q).2
  have hr := B.bounds B.hi B.nonempty (Nat.le_refl _)
  have hlt : q * (B.rank B.hi - B.origin) < q * B.width :=
    Nat.mul_lt_mul_of_pos_left (by omega) hq
  have : ¬B.mark q q ≤ B.hi := by
    rw [B.mark_le_iff hq ⟨B.nonempty, Nat.le_refl _⟩]
    exact Nat.not_le.mpr hlt
  omega

theorem bucket_lt {q t : ℕ} (hq : 0 < q) (ht : B.lo ≤ t ∧ t ≤ B.hi) :
    q * (B.rank t - B.origin) / B.width < q := by
  have hr := B.bounds t ht.1 ht.2
  exact (Nat.div_lt_iff_lt_mul B.width_pos).mpr (Nat.mul_lt_mul_of_pos_left (by omega) hq)

/-- The floor identity for cuts in the block. The extra one is the left endpoint. -/
theorem count_eq {q t : ℕ} (hq : 0 < q) (ht : B.lo ≤ t ∧ t ≤ B.hi) :
    B.count q t = q * (B.rank t - B.origin) / B.width + 1 := by
  have hs := B.bucket_lt hq ht
  unfold count
  rw [before_eq (m := q * (B.rank t - B.origin) / B.width + 1), Nat.min_eq_right (by omega)]
  intro i _
  rw [B.mark_le_iff hq ht, Nat.lt_succ_iff, Nat.le_div_iff_mul_le B.width_pos]

theorem count_iff {q t : ℕ} (hq : 0 < q) :
    B.lo ≤ t ∧ t ≤ B.hi ↔ 1 ≤ B.count q t ∧ B.count q t ≤ q := by
  constructor
  · intro ht
    rw [B.count_eq hq ht]
    have := B.bucket_lt hq ht
    exact ⟨Nat.succ_pos _, this⟩
  · intro h
    constructor
    · by_cases ht : t < B.lo
      · have hz : B.count q t = 0 := by
          unfold count
          rw [before_eq (m := 0), Nat.min_eq_right (Nat.zero_le _)]
          intro i _
          have := B.mark_bounds q i
          omega
        omega
      · omega
    · by_cases ht : B.hi < t
      · have hz : B.count q t = q+1 := by
          unfold count
          rw [before_eq (m := q+1), Nat.min_self]
          intro i hi
          have := B.mark_bounds q i
          omega
        omega
      · omega

/-- Recover a rank using only the number of successful comparisons. -/
noncomputable def estimate (q t : ℕ) : ℝ :=
  (B.origin : ℝ) + ((B.count q t - 1 : ℕ) : ℝ) * B.width / q

/-- Within the block the estimate always rounds down, with strict error
less than a single step of the grid. -/
theorem estimate_bounds {q t : ℕ} (hq : 0 < q) (ht : B.lo ≤ t ∧ t ≤ B.hi) :
    B.estimate q t ≤ (B.rank t : ℝ) ∧ (B.rank t : ℝ) < B.estimate q t + (B.width : ℝ) / q := by
  let k := q * (B.rank t - B.origin) / B.width
  have hlo : k * B.width ≤ q * (B.rank t - B.origin) := Nat.div_mul_le_self _ _
  have hhi : q * (B.rank t - B.origin) < k * B.width + B.width := Nat.lt_div_mul_add B.width_pos
  have hlo' : (k : ℝ) * B.width ≤ (q : ℝ) * ((B.rank t - B.origin : ℕ) : ℝ) := by
    exact_mod_cast hlo
  have hhi' : (q : ℝ) * ((B.rank t - B.origin : ℕ) : ℝ) < (k : ℝ) * B.width + B.width := by
    exact_mod_cast hhi
  rw [Nat.cast_sub (B.bounds t ht.1 ht.2).1] at hlo' hhi'
  unfold estimate
  rw [B.count_eq hq ht, Nat.add_sub_cancel]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor <;> field_simp <;> linarith

theorem estimate_error {q t : ℕ} (hq : 0 < q) (ht : B.lo ≤ t ∧ t ≤ B.hi) :
    |B.estimate q t - (B.rank t : ℝ)| < (B.width : ℝ) / q := by
  obtain ⟨hl, hu⟩ := B.estimate_bounds hq ht
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

end Block

/-! ## Sparse dyadic trees and verification paths

The physical interval is now half-open, so both a missing child and the
cut immediately after the left child are represented without sentinels.
A split `j` at a node with cuts `[l,u)` assigns `[l,j)` to the left child
and `[j,u)` to the right child. In particular `j = l` and `j = u` are legal.
-/

/-- A boundary separates the ranks on its two sides, even if a jump skips
the threshold or the maximum in its definition is empty. -/
theorem boundary_separates {r : ℕ → ℕ} {l z u : ℕ}
    (hm : ∀ i j, l ≤ i → i ≤ j → j < u → r i ≤ r j)
    {t : ℕ} (ht : l ≤ t) (htu : t < u) :
    r t < z ↔ t < boundary r l z u := by
  constructor
  · exact (boundary_le_iff.mp (Nat.le_refl (boundary r l z u))).2 t ht htu
  · intro h
    by_contra hn
    have hc : boundary r l z u ≤ t := by
      refine boundary_le_iff.mpr ⟨ht, fun j _ hju hjz => ?_⟩
      by_cases hj : t ≤ j
      · exact (hn (Nat.lt_of_le_of_lt (hm _ _ ht hj hju) hjz)).elim
      · omega
    omega

/-- Only physical split positions are stored. No ranks or threshold answers
are stored in the tree. -/
inductive Tree where
  | gap
  | leaf
  | node (split : ℕ) (left right : Tree)
  deriving Repr

namespace Tree

/-- Semantic invariant established by leaf ranks and local split checks.
The height `h` represents a rank interval `[a,a+2^h)`. -/
def Valid (r : ℕ → ℕ) : Tree → ℕ → ℕ → ℕ → ℕ → Prop
  | .gap, _, l, u, _ => l = u
  | .leaf, 0, l, u, a => l ≤ u ∧ ∀ t, l ≤ t → t < u → r t = a
  | .node j L R, h+1, l, u, a =>
    l ≤ j ∧ j ≤ u ∧ Valid r L h l j a ∧ Valid r R h j u (a + 2^h)
  | _, _, _, _, _ => False

/-- Build a sparse tree from the ranks. The scan `boundary` is used only
during construction. -/
def build (r : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Tree
  | 0, l, u, _ => if l = u then .gap else .leaf
  | h+1, l, u, a =>
    if l = u then .gap else
    let j := boundary r l (a + 2^h) u
    .node j (build r h l j a) (build r h j u (a + 2^h))

theorem build_valid {r : ℕ → ℕ} {h l u a : ℕ}
    (hlu : l ≤ u)
    (hm : ∀ i j, l ≤ i → i ≤ j → j < u → r i ≤ r j)
    (hb : ∀ t, l ≤ t → t < u → a ≤ r t ∧ r t < a + 2^h) :
    Valid r (build r h l u a) h l u a := by
  induction h generalizing l u a with
  | zero =>
    rw [build]
    split
    · exact (show l = u from by assumption)
    · refine ⟨hlu, fun t htl htu => ?_⟩
      have := hb t htl htu
      simp only [pow_zero] at this
      omega
  | succ h ih =>
    rw [build]
    split
    · exact (show l = u from by assumption)
    · let j := boundary r l (a + 2^h) u
      have hj : l ≤ j ∧ j ≤ u := boundary_bounds hlu
      refine ⟨hj.1, hj.2, ih hj.1 ?_ ?_, ih hj.2 ?_ ?_⟩
      · exact fun i k hi hik hk => hm i k hi hik (by omega)
      · intro t htl htj
        have htu : t < u := by omega
        exact ⟨(hb t htl htu).1, (boundary_separates hm htl htu).mpr htj⟩
      · exact fun i k hi hik hk => hm i k (by omega) hik hk
      · intro t htj htu
        have htl : l ≤ t := by omega
        have hn : ¬r t < a + 2^h := fun hlt =>
          (Nat.not_lt.mpr htj) ((boundary_separates hm htl htu).mp hlt)
        have := hb t htl htu
        rw [pow_succ] at this
        omega

variable {r : ℕ → ℕ} {T : Tree} {h l u a z : ℕ}

theorem Valid.bounds (hv : Valid r T h l u a) :
    l ≤ u ∧ ∀ t, l ≤ t → t < u → a ≤ r t ∧ r t < a + 2^h := by
  induction T generalizing h l u a with
  | gap =>
    rw [Valid] at hv
    exact ⟨by omega, fun _ _ _ => by omega⟩
  | leaf =>
    cases h with
    | zero =>
      rw [Valid] at hv
      refine ⟨hv.1, fun t htl htu => ?_⟩
      simp [hv.2 t htl htu]
    | succ h => simp [Valid] at hv
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Valid] at hv
    | succ h =>
      rw [Valid] at hv
      obtain ⟨hl, hu, hL, hR⟩ := hv
      refine ⟨by omega, fun t htl htu => ?_⟩
      rw [pow_succ]
      by_cases ht : t < j
      · have := (ihL hL).2 t htl ht
        omega
      · have := (ihR hR).2 t (by omega) htu
        omega

/-- Follow one path of length at most `fuel`. This procedure uses only
the splits, the current physical and rank intervals and the threshold. -/
def locate : Tree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .gap, _, _, l, _, _, _ => l
  | .leaf, _, _, l, u, a, z => if z ≤ a then l else u
  | .node j L R, fuel, h, l, u, a, z =>
    if z ≤ a then l else if a + 2^h ≤ z then u else
    match fuel, h with
    | d+1, e+1 =>
      if z = a + 2^e then j else
      if z < a + 2^e then locate L d e l j a z
      else locate R d e j u (a + 2^e) z
    | _, _ => l

/-- If the threshold is aligned with the grid after `fuel` bisections,
the returned position separates all cuts below the threshold from the rest.
The proof also covers heights smaller than the available fuel. -/
theorem Valid.locate_spec {fuel : ℕ} (hv : Valid r T h l u a)
    (hz : 2^(h-fuel) ∣ z-a) :
    let c := locate T fuel h l u a z
    l ≤ c ∧ c ≤ u ∧ ∀ t, l ≤ t → t < u → (r t < z ↔ t < c) := by
  induction T generalizing fuel h l u a with
  | gap =>
    rw [Valid] at hv
    simp only [locate]
    exact ⟨le_rfl, by omega, fun _ _ _ => by omega⟩
  | leaf =>
    cases h with
    | succ h => simp [Valid] at hv
    | zero =>
      rw [Valid] at hv
      simp only [locate]
      split
      · refine ⟨le_rfl, hv.1, fun t htl htu => ?_⟩
        rw [hv.2 t htl htu]
        omega
      · refine ⟨hv.1, le_rfl, fun t htl htu => ?_⟩
        rw [hv.2 t htl htu]
        omega
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Valid] at hv
    | succ h =>
      have hb := hv.bounds
      rw [Valid] at hv
      obtain ⟨hl, hu, hL, hR⟩ := hv
      simp only [locate]
      split
      · refine ⟨le_rfl, hb.1, fun t htl htu => ?_⟩
        have := hb.2 t htl htu
        omega
      split
      · refine ⟨hb.1, le_rfl, fun t htl htu => ?_⟩
        have := hb.2 t htl htu
        omega
      cases fuel with
      | zero =>
        rw [Nat.sub_zero] at hz
        have := Nat.le_of_dvd (show 0 < z-a by omega) hz
        omega
      | succ d =>
        rw [Nat.succ_sub_succ_eq_sub] at hz
        simp only
        split
        · refine ⟨hl, hu, fun t htl htu => ?_⟩
          by_cases ht : t < j
          · have := hL.bounds.2 t htl ht
            omega
          · have := hR.bounds.2 t (by omega) htu
            omega
        split
        · obtain ⟨hc, hc', hs⟩ := ihL hL hz
          refine ⟨hc, by omega, fun t htl htu => ?_⟩
          by_cases ht : t < j
          · exact hs t htl ht
          · have := hR.bounds.2 t (by omega) htu
            omega
        · have hz' : 2^(h-d) ∣ z - (a + 2^h) := by
            rw [← Nat.sub_sub]
            exact Nat.dvd_sub hz (Nat.pow_dvd_pow 2 (Nat.sub_le _ _))
          obtain ⟨hc, hc', hs⟩ := ihR hR hz'
          refine ⟨by omega, hc', fun t htl htu => ?_⟩
          by_cases ht : t < j
          · have := hL.bounds.2 t htl ht
            omega
          · exact hs t (by omega) htu

theorem Valid.locate_eq {fuel : ℕ} (hv : Valid r T h l u a)
    (hz : 2^(h-fuel) ∣ z-a) :
    locate T fuel h l u a z = boundary r l z u := by
  obtain ⟨hl, hu, hs⟩ := hv.locate_spec hz
  exact (boundary_eq hl hu hs).symm

end Tree

namespace Block

variable (B : Block)

/-- The dyadic thresholds align after `d` bisections. When `h < d`, they
all align with boundaries of unit rank intervals by integer rounding. -/
theorem threshold_aligned {h : ℕ} (hw : B.width = 2^h) (d ν : ℕ) :
    2^(h-d) ∣ B.threshold (2^d) ν - B.origin := by
  rw [threshold, Nat.add_sub_cancel_left, hw]
  by_cases hd : d ≤ h
  · have heq : ceilDiv (ν * 2^h) (2^d) = ν * 2^(h-d) := by
      have he : ν * 2^h = 2^d * (ν * 2^(h-d)) := by
        rw [Nat.mul_comm (2^d), Nat.mul_assoc, Nat.pow_sub_mul_pow _ hd]
      have hp := Nat.two_pow_pos d
      apply Nat.le_antisymm
      · exact (ceilDiv_le_iff hp).mpr he.le
      · have hb := (ceilDiv_le_iff hp).mp (Nat.le_refl (ceilDiv (ν * 2^h) (2^d)))
        nth_rw 1 [he] at hb
        exact Nat.le_of_mul_le_mul_left hb hp
    rw [heq]
    exact Nat.dvd_mul_left _ _
  · simp [Nat.sub_eq_zero_of_le (by omega : h ≤ d)]

/-- On any valid tree, verification of a mark with `q = 2^d` reads at most
`d` child edges and recovers precisely its position. -/
theorem verify {h : ℕ} {T : Tree} (hw : B.width = 2^h)
    (hv : Tree.Valid B.rank T h B.lo (B.hi+1) B.origin) (d ν : ℕ) :
    T.locate d h B.lo (B.hi+1) B.origin (B.threshold (2^d) ν) = B.mark (2^d) ν :=
  hv.locate_eq (B.threshold_aligned hw d ν)

/-- In particular, every dyadic block admits one sparse tree that works for
all choices of resolution and threshold simultaneously. -/
theorem build_verify {h : ℕ} (hw : B.width = 2^h) (d ν : ℕ) :
    (Tree.build B.rank h B.lo (B.hi+1) B.origin).locate d h B.lo (B.hi+1)
      B.origin (B.threshold (2^d) ν) = B.mark (2^d) ν := by
  apply B.verify hw _ d ν
  refine Tree.build_valid (Nat.le_succ_of_le B.nonempty) ?_ ?_
  · exact fun i j hi hij hj => B.mono i j hi hij (by omega)
  · intro t htl htu
    rw [← hw]
    exact B.bounds t htl (by omega)

end Block

namespace Block

variable (B : Block)

/-- Indices whose thresholds are strictly inside the rank interval `[a,a+w)`.
Boundary queries require no further descent. -/
def pending (q a w : ℕ) : Finset ℕ :=
  (Finset.range (q+1)).filter fun ν => a < B.threshold q ν ∧ B.threshold q ν < a+w

/-- At every descendant the pending indices form a prescribed consecutive
interval, which may be empty. -/
theorem mem_pending {q a w ν : ℕ} (hq : 0 < q) (ha : B.origin ≤ a) (hw : 0 < w) :
    ν ∈ B.pending q a w ↔ ν ≤ q ∧ q * (a-B.origin) / B.width < ν ∧
      ν ≤ q * (a-B.origin + w - 1) / B.width := by
  rw [pending, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, threshold,
    ← Nat.not_le (a := ν) (b := q * (a - B.origin) / B.width),
    Nat.le_div_iff_mul_le B.width_pos, Nat.le_div_iff_mul_le B.width_pos,
    ← ceilDiv_le_iff hq, ← ceilDiv_le_iff hq]
  omega

/-- At depth `i` one needs at most `⌊q / 2^i⌋ + 1` indices. -/
theorem pending_card_le {q a w i : ℕ} (hq : 0 < q) (ha : B.origin ≤ a)
    (hw : 0 < w) (hi : B.width = 2^i * w) :
    (B.pending q a w).card ≤ q / 2^i + 1 := by
  let k := q * (a-B.origin) / B.width + 1
  have hk : ∀ ν ∈ B.pending q a w, k ≤ ν :=
    fun _ h => ((B.mem_pending hq ha hw).mp h).2.1
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range (q / 2^i + 1))
    (fun ν => ν - k) ?_ ?_) (Finset.card_range _).le
  · intro ν hν
    have hu := ((B.mem_pending hq ha hw).mp hν).2.2
    have hu' := (Nat.le_div_iff_mul_le B.width_pos).mp hu
    have hpu : ν * B.width ≤ q * (a-B.origin) + q*w := by
      rw [← Nat.mul_add]
      exact hu'.trans (Nat.mul_le_mul_left q (Nat.sub_le _ _))
    have hpl : q * (a-B.origin) < k * B.width := by
      unfold k
      rw [Nat.succ_mul]
      exact Nat.lt_div_mul_add B.width_pos
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    apply Nat.le_of_mul_le_mul_right _ hw
    rw [Nat.mul_assoc, ← hi, Nat.sub_mul]
    omega
  · intro ν hν μ hμ he
    have := hk _ hν
    have := hk _ hμ
    change ν - k = μ - k at he
    omega

end Block

end IntervalSums.Marks
