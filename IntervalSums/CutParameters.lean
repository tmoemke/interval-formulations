/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutUniformPaths

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing levels and table widths for several counts

All coordinates share the slot bound g n. Capping the requested scale at
this bound avoids any dependence of the height on large input scales.
-/

namespace IntervalSums.CutParameters
open CutCounters

noncomputable section

/-- Least nonnegative exponent covering x, including x ≤ 1. -/
def cover (x : ℝ) : ℕ := Nat.clog 2 ⌈x⌉₊

theorem cover_le_iff {x : ℝ} {t : ℕ} : cover x ≤ t ↔ x ≤ (2 : ℝ)^t := by
  rw [cover, Nat.clog_le_iff_le_pow (by decide), Nat.ceil_le]
  push_cast
  rfl

theorem cover_spec (x : ℝ) : x ≤ (2 : ℝ)^cover x := cover_le_iff.mp le_rfl

theorem cover_upper (x : ℝ) : cover x = 0 ∨ (2 : ℝ)^cover x < 2*x := by
  cases ht : cover x with
  | zero => exact Or.inl rfl
  | succ t =>
    have h : (2 : ℝ)^t < x := lt_of_not_ge fun h => by
      have := cover_le_iff.mpr h
      omega
    right
    rw [pow_succ]
    linarith

def level (u : ℕ) (s : ℝ) := cover (min s u)

theorem level_le_iff {u t : ℕ} {s : ℝ} :
    level u s ≤ t ↔ min s (u : ℝ) ≤ (2 : ℝ)^t := cover_le_iff

theorem level_le {u h : ℕ} (htop : u ≤ 2^h) (s : ℝ) : level u s ≤ h :=
  level_le_iff.mpr ((min_le_right s (u : ℝ)).trans (by exact_mod_cast htop))

theorem level_small (u l : ℕ) (s : ℝ) :
    level u s ≤ l ∨ (2 : ℝ)^level u s ≤ 2*s := by
  unfold level
  rcases cover_upper (min s u) with h | h
  · exact Or.inl (h ▸ Nat.zero_le _)
  · exact Or.inr (h.le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))

theorem level_large {v u : ℕ} (hv : v ≤ u) (s : ℝ) :
    s ≤ (2 : ℝ)^level u s ∨ v ≤ 2^level u s := by
  rcases min_le_iff.mp (cover_spec (min s u)) with h | h
  · exact Or.inl h
  · right
    unfold level
    exact hv.trans (by exact_mod_cast h)

/-- The slots in the first j positions contain the whole prefix there. -/
theorem prefix_le {n : ℕ} {g r : ℕ → ℕ} (hg : StrictMono g)
    (h0 : r 0 = 0) (hsize : ∀ i, i < n → r (i+1) - r i ≤ g (i+1) - g i)
    {j : ℕ} (hj : j ≤ n) : r j ≤ g j := by
  induction j with
  | zero => rw [h0]; exact Nat.zero_le _
  | succ j ih =>
    have := hsize j hj
    have hinc : g j < g (j+1) := hg (Nat.lt_succ_self j)
    have := ih (by omega)
    omega

/-- Input data without any dyadic bracketing assumptions. -/
structure Data (Y C I D A : Type) (n : ℕ) where
  query : D → I
  cut : D → ℕ
  a : I → ℕ
  b : I → ℕ
  scale : C → I → ℝ
  g : ℕ → ℕ
  R : Y → C → ℕ → ℕ
  arc : Y → D → A
  score : D → A → (C × Bool → ℝ) → ℝ
  hab : ∀ i, a i ≤ b i
  hbn : ∀ i, b i ≤ n
  hj : ∀ d, a (query d) ≤ cut d ∧ cut d ≤ b (query d)
  hs : ∀ c i, 0 < scale c i
  hg : StrictMono g
  hg0 : g 0 = 0
  mono : ∀ y c, Nondecreasing (R y c)
  zero : ∀ y c, R y c 0 = 0
  size : ∀ y c j, j < n → R y c (j+1) - R y c j ≤ g (j+1) - g j
  lip : ∀ d c r s t, 0 ≤ t →
    (∀ j, r j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) →
    (∀ j, |r j - s j| ≤ t) → |score d c r - score d c s| ≤ t

variable {Y C I D A : Type} {n : ℕ}

theorem Data.endpoint_le (X : Data Y C I D A n) (y : Y) (c : C) (i : I) :
    X.R y c (X.b i) ≤ X.g n :=
  (X.mono y c (X.hbn i)).trans (prefix_le X.hg (X.zero y c) (X.size y c) le_rfl)

/-- Any height covering the slots suffices, even if some scales exceed 2^h. -/
def Data.instanceAt (X : Data Y C I D A n) (l : ℕ) {h : ℕ} (htop : X.g n ≤ 2^h) :
    CutFormulation.Instance Y C I D A n h l where
  query := X.query
  cut := X.cut
  a := X.a
  b := X.b
  scale := X.scale
  lev c i := level (X.g n) (X.scale c i)
  g := X.g
  R := X.R
  arc := X.arc
  score := X.score
  hab := X.hab
  hbn := X.hbn
  hj := X.hj
  hl _ _ := level_le htop _
  hs := X.hs
  small _ _ := level_small _ _ _
  large y c i := level_large (X.endpoint_le y c i) _
  hg := X.hg
  hg0 := X.hg0
  mono := X.mono
  zero := X.zero
  size := X.size
  lip := X.lip

def height (u : ℕ) := u.log2 + 1

theorem height_spec (u : ℕ) : u ≤ 2^height u := Nat.lt_log2_self.le

def resolution (ε : ℝ) := cover (8/ε)

theorem resolution_le_iff {l : ℕ} {ε : ℝ} :
    resolution ε ≤ l ↔ 8/ε ≤ (2 : ℝ)^l := cover_le_iff

theorem resolution_lower (ε : ℝ) : 8/ε ≤ (2 : ℝ)^resolution ε := cover_spec _

variable {ε : ℝ}

theorem resolution_upper (hε : 0 < ε) (h1 : ε ≤ 1) :
    (2 : ℝ)^resolution ε < 16/ε := by
  unfold resolution
  rcases cover_upper (8/ε) with h | h
  · rw [h, pow_zero, lt_div_iff₀ hε]
    linarith
  · rw [← mul_div_assoc] at h
    norm_num at h
    exact h

theorem resolution_error (hε : 0 < ε) : (2 : ℝ) / 2^resolution ε ≤ ε / 4 := by
  have := (div_le_iff₀ hε).mp (resolution_lower ε)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Automatic parameters for both the averaged and uniform formulations. -/
def Data.build (X : Data Y C I D A n) (ε : ℝ) :
    CutFormulation.Instance Y C I D A n (height (X.g n)) (resolution ε) :=
  X.instanceAt (resolution ε) (height_spec _)

/-- The factor 2 counts the two directions of each stream. -/
theorem two_caps (hε : 0 < ε) (h1 : ε ≤ 1) :
    2 * (2 : ℝ)^resolution ε ≤ 32/ε := by
  calc
    _ ≤ 2 * (16/ε) := by gcongr; exact (resolution_upper hε h1).le
    _ = _ := by rw [← mul_div_assoc]; norm_num

theorem uniform_bits (u : ℕ) (hε : 0 < ε) (h1 : ε ≤ 1) :
    (CutUniform.bits u (height u) (2^resolution ε) : ℝ) ≤
      (32/ε) * (height u + 1 : ℝ) * height u := by
  unfold CutUniform.bits height
  push_cast
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (two_caps hε h1) (by positivity)) (by positivity)

private theorem grid_bound (d P : ℕ) (hε : 0 < ε) :
    ⌈24 * ((2^resolution ε : ℕ) : ℝ) / ((ε/4)^P / d)⌉₊ ≤
      24 * 2^(resolution ε * (P+1) + height d) := by
  apply Nat.ceil_le.mpr
  push_cast
  have he : 4/ε ≤ (2 : ℝ)^resolution ε :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) hε.le) (resolution_lower ε)
  have hd : (d : ℝ) ≤ (2 : ℝ)^height d := by exact_mod_cast height_spec d
  calc
    _ = 24 * (2 : ℝ)^resolution ε * (4/ε)^P * d := by
      rw [div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow, inv_div]
      ring
    _ ≤ 24 * (2 : ℝ)^resolution ε * ((2 : ℝ)^resolution ε)^P * 2^height d := by
      gcongr
    _ = _ := by rw [pow_add, pow_mul, pow_succ]; ring

private theorem grid_digits {k a : ℕ} (hk : k ≤ 24 * 2^a) :
    CutCode.widthOf k + 1 ≤ 7 + a := by
  have h : (2*k+2).log2 < 6 + a := by
    rw [Nat.log2_lt (by omega), pow_add]
    have hp : 0 < 2^a := Nat.pow_pos (by decide)
    norm_num
    omega
  unfold CutCode.widthOf Machine.digits
  omega

/-- A rank word for one cap position in one direction. -/
def rankBound (m d h l P : ℕ) :=
  (2*m).log2 + h + (h+1) * (7 + (l * (P+1) + height d))

theorem finite_bits (m d h P : ℕ) (hε : 0 < ε) (h1 : ε ≤ 1) :
    (CutPaths.bits m d h (resolution ε) ((ε/4)^P) : ℝ) ≤
      (32/ε) * rankBound m d h (resolution ε) P := by
  have hr : CutCode.rankBits ⌈24 * ((2^resolution ε : ℕ) : ℝ) / ((ε/4)^P / d)⌉₊ m h ≤
      rankBound m d h (resolution ε) P :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (grid_digits (grid_bound d P hε))) _
  unfold CutPaths.bits
  rw [Nat.cast_mul]
  refine mul_le_mul ?_ (Nat.cast_le.mpr hr) (by positivity) (by positivity)
  push_cast
  exact two_caps hε h1


namespace Data
open CutPaths CutVector Mixed

variable [Fintype I] [Nonempty I] [Fintype C] [Nonempty C] [Fintype D]
    (X : Data Y C I D A n)

/-- For a signed objective the rank bound only needs P = 1. -/
theorem signed (w : D → ℝ) (hε : 0 < ε) (h1 : ε ≤ 1) :
    let M := X.build ε
    ∃ B : ℕ, (B : ℝ) ≤ (32/ε) *
        rankBound (Fintype.card I) (Fintype.card C) (height (X.g n)) (resolution ε) 1 ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
        ∀ cost : Y → ℝ, ∀ x : Expanded Y C n B,
          (∀ z : Expanded Y C n B, M.penalized T cost w z ≤ M.penalized T cost w x) →
          ∀ y, CutVector.value w (cost y) (M.actual y) - ε * mass w ≤
            CutVector.value w (cost x.1) (M.actual x.1) := by
  intro M
  refine ⟨CutPaths.bits _ _ _ _ (ε/4), ?_, M.signed w hε (resolution_error hε)⟩
  simpa only [pow_one] using finite_bits (Fintype.card I) (Fintype.card C)
    (height (X.g n)) 1 hε h1

variable [Fintype Y] [DecidableEq C] {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The averaged formulation and its per-coordinate list index length. -/
theorem finite (e : Y → E) {μ : I → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {P : ℕ} (hP : 0 < P) {p : Exponent} (hp : Anchor.AtMost P p)
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    let M := X.build ε
    ∃ B : ℕ, (B : ℝ) ≤ (32/ε) *
        rankBound (Fintype.card I) (Fintype.card C) (height (X.g n)) (resolution ε) P ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
        Approx X.query μ p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
          ((budgetLift μ (M.bad (B := B) T) ((ε/4)^P)).proj (fun x => (e x.1, M.output T x))) := by
  intro M
  exact ⟨_, finite_bits _ _ _ P hε h1, M.finite e hμ hs hP hp hε (resolution_error hε)⟩

omit [Nonempty C] in
/-- The uniform formulation has no dependence on prices or exponents. -/
theorem uniform (e : Y → E) (hε : 0 < ε) (h1 : ε ≤ 1) :
    let M := X.build ε
    let h := height (X.g n)
    ∃ B : ℕ, (B : ℝ) ≤ (32/ε) * (h + 1 : ℝ) * h ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
        ∀ μ : I → ℝ, (∀ i, 0 < μ i) → (∑ i, μ i) = 1 → ∀ p : Exponent,
          Approx X.query μ p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
            ((Lift.simplex (M.Passing B T)).proj (fun x => (e x.val.1, M.output T x.val))) := by
  intro M h
  exact ⟨_, uniform_bits (X.g n) hε h1, M.uniform e ((resolution_error hε).trans (by linarith))⟩

/-- Choose the smaller bound using integer comparisons only. The comparison
is independent of the possibly very small budget (ε/4)^P. -/
theorem best (e : Y → E) {μ : I → ℝ} (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    {P : ℕ} (hP : 0 < P) {p : Exponent} (hp : Anchor.AtMost P p)
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    let M := X.build ε
    let h := height (X.g n)
    let r := rankBound (Fintype.card I) (Fintype.card C) h (resolution ε) P
    ∃ B : ℕ, (B : ℝ) ≤ (32/ε) * (min r ((h+1)*h) : ℕ) ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
        Approx X.query μ p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
          (if r ≤ (h+1)*h then
            (budgetLift μ (M.bad (B := B) T) ((ε/4)^P)).proj (fun x => (e x.1, M.output T x))
          else
            (Lift.simplex (M.Passing B T)).proj (fun x => (e x.val.1, M.output T x.val))) := by
  intro M h r
  by_cases hr : r ≤ (h+1)*h
  · obtain ⟨B,hB,T,ht,ha⟩ := X.finite e (fun i => (hμ i).le) hs hP hp hε h1
    rw [min_eq_left hr]
    refine ⟨B,hB,T,ht,?_⟩
    rw [if_pos hr]
    exact ha
  · obtain ⟨B,hB,T,ht,ha⟩ := X.uniform e hε h1
    rw [min_eq_right (le_of_not_ge hr), Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    refine ⟨B,hB,T,ht,?_⟩
    rw [if_neg hr]
    exact ha μ hμ hs p

end Data

/-- A state stores one prefix and one list index per coordinate. -/
theorem state_count (u B d : ℕ) :
    ((u+1)*2^B)^d ≤ 2^(d*(height u + B)) := by
  rw [Nat.mul_comm d, pow_mul, pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (show u+1 ≤ 2^height u from
    Nat.lt_log2_self)) _

end
end IntervalSums.CutParameters
