/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model
public import IntervalSums.Marks
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Prod

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Leading digits and local gap checks

The precision condition is `δ * 2^(D-1) ≥ 1`. The paper takes `δ = ε/8`
and `D = ⌈log₂(16/ε)⌉`. All stored distances are natural numbers.
-/

namespace IntervalSums.Truncation

/-- Number of discarded low bits. -/
def shift (D v : ℕ) : ℕ := Nat.log 2 v + 1 - D

/-- Keep the leading `D` binary digits. -/
def tau (D v : ℕ) : ℕ := v / 2^(shift D v) * 2^(shift D v)

@[simp] theorem tau_zero (D : ℕ) : tau D 0 = 0 := by simp [tau]

theorem tau_le (D v : ℕ) : tau D v ≤ v := Nat.div_mul_le_self _ _

theorem error_nat {D : ℕ} (hD : 0 < D) (v : ℕ) :
    2^(D-1) * (v - tau D v) ≤ tau D v := by
  by_cases hv : v = 0
  · simp [hv]
  by_cases h : shift D v = 0
  · simp [tau, h]
  have he : D - 1 + shift D v = Nat.log 2 v := by
    unfold shift at *
    omega
  have hlo : 2^(D-1) ≤ v / 2^(shift D v) := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add, he]
    exact Nat.pow_log_le_self _ hv
  have herr : v - tau D v ≤ 2^(shift D v) := by
    have hu : v < tau D v + 2^(shift D v) := Nat.lt_div_mul_add (Nat.two_pow_pos _)
    exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact hu.le)
  exact Nat.mul_le_mul hlo herr

private theorem floor_coarsen {b v u U : ℕ} (hu : 0 < u) (hb : u ∣ b) (hU : u ∣ U) :
    (b + v / u * u) / U = (b + v) / U := by
  obtain ⟨k, rfl⟩ := hU
  obtain ⟨j, rfl⟩ := hb
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ hu, Nat.mul_div_right _ hu, Nat.add_comm (u*j),
    Nat.add_mul_div_left _ _ hu, Nat.add_comm j]

private theorem shift_le {D v t : ℕ} (hD : 0 < D) (hv : v < 2^t) : shift D v ≤ t := by
  unfold shift
  by_cases hz : v = 0
  · rw [hz, Nat.log_zero_right]
    omega
  · have := Nat.log_lt_of_lt_pow hz hv
    omega

private theorem log_leading {v t : ℕ} (hv : v < 2^t) : Nat.log 2 (2^t + v) = t := by
  apply Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _)
  rw [Nat.pow_succ]
  omega

/-- Extending a truncated distance by a new leading bit gives exactly the
truncation of the extended true distance. There is no loss per level. -/
theorem tau_leading {D v t : ℕ} (hD : 0 < D) (hv : v < 2^t) :
    tau D (2^t + tau D v) = tau D (2^t + v) := by
  have h₁ : shift D (2^t + tau D v) = t + 1 - D := by
    rw [shift, log_leading ((tau_le D v).trans_lt hv)]
  have h₂ : shift D (2^t + v) = t + 1 - D := by rw [shift, log_leading hv]
  have hs : shift D v ≤ t + 1 - D := by
    unfold shift
    by_cases hz : v = 0
    · rw [hz, Nat.log_zero_right]
      omega
    · have := Nat.log_lt_of_lt_pow hz hv
      omega
  rw [tau, h₁]
  conv_rhs => rw [tau, h₂]
  exact congrArg (· * 2^(t+1-D))
    (floor_coarsen (Nat.two_pow_pos _) (Nat.pow_dvd_pow 2 (shift_le hD hv))
      (Nat.pow_dvd_pow 2 hs))

/-- The state alphabet has at most `(H+2)2^D` different distances when the
root has height `H+1`. -/
theorem tau_card {D : ℕ} (hD : 0 < D) (H : ℕ) :
    ((Finset.range (2^(H+1))).image (tau D)).card ≤ (H+2) * 2^D := by
  let codes := Finset.range (H+2) ×ˢ Finset.range (2^D)
  let decode := fun p : ℕ × ℕ => p.2 * 2^p.1
  have hs : (Finset.range (2^(H+1))).image (tau D) ⊆ codes.image decode := by
    rw [Finset.image_subset_iff]
    intro v hv
    have he := shift_le hD (Finset.mem_range.mp hv)
    have hm : v / 2^(shift D v) < 2^D := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) v)
      apply Nat.pow_le_pow_right (by decide)
      unfold shift
      omega
    exact Finset.mem_image.mpr ⟨(shift D v, v / 2^(shift D v)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he),
        Finset.mem_range.mpr hm⟩, rfl⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

variable {D : ℕ} {δ : ℝ}

/-- The truncation is a one-sided relative approximation. -/
theorem tau_bounds (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1)) (v : ℕ) :
    (tau D v : ℝ) ≤ v ∧ (v : ℝ) ≤ (1+δ) * tau D v := by
  have hlo : (tau D v : ℝ) ≤ v := by exact_mod_cast tau_le D v
  have herr : (2 : ℝ)^(D-1) * ((v - tau D v : ℕ) : ℝ) ≤ tau D v := by
    exact_mod_cast error_nat hD v
  rw [Nat.cast_sub (tau_le D v)] at herr
  have hd : 0 ≤ δ := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le (show 0 ≤ (2 : ℝ)^(D-1) by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr hlo)
  have h₂ := mul_le_mul_of_nonneg_left herr hd
  exact ⟨hlo, by linarith⟩

theorem precision {ε : ℝ} (h : 16 ≤ ε * 2^D) (hD : 0 < D) :
    1 ≤ (ε/8) * 2^(D-1) := by
  have he : (2 : ℝ)^D = 2^(D-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hD]
  rw [he] at h
  linarith

private theorem delta_nonneg (hδ : 1 ≤ δ * 2^(D-1)) : 0 ≤ δ := by
  by_contra! h
  linarith [mul_nonpos_of_nonpos_of_nonneg h.le (show 0 ≤ (2 : ℝ)^(D-1) by positivity)]

/-- The gap check uses just the two stored inner distances and the letter. -/
def passes (δ : ℝ) (b a x : ℕ) : Prop :=
  1 + b + a ≤ x ∧ (x : ℝ) ≤ (1+δ) * ((1 : ℝ) + b + a)

theorem exact_passes (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1)) (b a : ℕ) :
    passes δ (tau D b) (tau D a) (1 + b + a) := by
  refine ⟨Nat.add_le_add (Nat.add_le_add_left (tau_le _ _) _) (tau_le _ _), ?_⟩
  push_cast
  linarith [(tau_bounds hD hδ b).2, (tau_bounds hD hδ a).2, delta_nonneg hδ]

/-- Symmetric factor-`1+δ` comparison of two nonnegative numbers. -/
structure Close (δ x y : ℝ) : Prop where
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  x_le : x ≤ (1+δ) * y
  y_le : y ≤ (1+δ) * x

theorem Close.zero (δ : ℝ) : Close δ 0 0 := by
  constructor <;> simp

theorem Close.add {x y x' y' : ℝ} (h : Close δ x y) (h' : Close δ x' y') :
    Close δ (x + x') (y + y') := by
  obtain ⟨_, _, _, _⟩ := h
  obtain ⟨_, _, _, _⟩ := h'
  constructor <;> linarith

theorem passes.close {b a x y : ℕ} (hδ : 0 ≤ δ)
    (hx : passes δ b a x) (hy : passes δ b a y) : Close δ x y := by
  have hl (v : ℕ) (hv : passes δ b a v) :
      (1+δ) * ((1 : ℝ) + b + a) ≤ (1+δ) * v :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hv.1) (by linarith)
  exact ⟨by positivity, by positivity, hx.2.trans (hl _ hy), hy.2.trans (hl _ hx)⟩

private theorem clip_sub_le {x y s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s)
    (hy : 0 ≤ y) (hxy : x ≤ (1+δ)*y) :
    clip (x/s) - clip (y/s) ≤ δ := by
  by_cases h : 1 ≤ y/s
  · rw [clip_eq_one h]
    linarith [(clip_mem (x/s)).2]
  have hy' : 0 ≤ y/s := div_nonneg hy hs.le
  have hl : clip (y/s) = y/s := by
    rw [clip, max_eq_right hy', min_eq_right (by linarith)]
  have he : x/s ≤ (1+δ)*(y/s) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hxy hs.le
  have hu : clip (x/s) ≤ (1+δ)*(y/s) :=
    (min_le_right _ _).trans (max_le (by positivity) he)
  rw [hl]
  linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hδ]

theorem Close.clip_dist {x y s : ℝ} (h : Close δ x y) (hδ : 0 ≤ δ) (hs : 0 < s) :
    |clip (x/s) - clip (y/s)| ≤ δ := by
  rw [abs_sub_le_iff]
  exact ⟨clip_sub_le hδ hs h.y_nonneg h.x_le, clip_sub_le hδ hs h.x_nonneg h.y_le⟩

open Marks

/-- Two truncated distances computed from split positions alone. The values
at empty children are ignored. -/
def distances (D : ℕ) : Tree → ℕ → ℕ → ℕ → ℕ × ℕ
  | .node j L R, h+1, l, u =>
    let p := distances D L h l j
    let q := distances D R h j u
    (if j = l then tau D (2^h + q.1) else p.1,
     if j = u then tau D (2^h + p.2) else q.2)
  | _, _, _, _ => (0,0)

variable {r : ℕ → ℕ} {T : Tree} {h l u a : ℕ}

/-- The bottom-up computation returns exactly the truncated distances of
the extreme cuts of every occupied node. -/
theorem distances_eq (hD : 0 < D) (hv : Tree.Valid r T h l u a) (hne : l < u) :
    distances D T h l u = (tau D (r l - a), tau D (a + 2^h - 1 - r (u-1))) := by
  induction T generalizing h l u a with
  | gap =>
    rw [Tree.Valid] at hv
    omega
  | leaf =>
    cases h with
    | succ h => simp [Tree.Valid] at hv
    | zero =>
      rw [Tree.Valid] at hv
      simp [distances, hv.2 l le_rfl hne, hv.2 (u-1) (by omega) (by omega)]
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Tree.Valid] at hv
    | succ h =>
      rw [Tree.Valid] at hv
      obtain ⟨hl, hu, hL, hR⟩ := hv
      simp only [distances, Prod.mk.injEq, Nat.pow_succ]
      constructor
      · split
        · rename_i he
          subst j
          rw [ihR hR hne]
          have hb := hR.bounds.2 l le_rfl hne
          simp only
          rw [tau_leading hD (by omega)]
          congr 1
          omega
        · rw [ihL hL (by omega)]
      · split
        · rename_i he
          subst j
          rw [ihL hL hne]
          have hb := hL.bounds.2 (u-1) (by omega) (by omega)
          simp only
          rw [tau_leading hD (by omega)]
          congr 1
          omega
        · rw [ihR hR (by omega)]
          simp only
          congr 1
          omega

/-- For a split with two occupied children the true gap always passes
the comparison against their truncated distances. -/
theorem split_passes {L R : Tree} {j : ℕ}
    (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1))
    (hL : Tree.Valid r L h l j a) (hR : Tree.Valid r R h j u (a + 2^h))
    (hl : l < j) (hu : j < u) :
    r (j-1) ≤ r j ∧ passes δ (distances D L h l j).2 (distances D R h j u).1 (r j - r (j-1)) := by
  have hb := hL.bounds.2 (j-1) (by omega) (by omega)
  have hc := hR.bounds.2 j le_rfl hu
  refine ⟨by omega, ?_⟩
  rw [distances_eq hD hL hl, distances_eq hD hR hu,
    show r j - r (j-1) = 1 + (a + 2^h - 1 - r (j-1)) + (r j - (a + 2^h)) by omega]
  exact exact_passes hD hδ _ _

/-- Position `i` carries a contribution between cuts `i` and `i+1`. Its
check occurs either inside a leaf or at the split separating the two cuts.
Only contributions and locally computed values appear in these tests. -/
def Checks (D : ℕ) (δ : ℝ) (X : ℕ → ℕ) : Tree → ℕ → ℕ → ℕ → Prop
  | .gap, _, _, _ => True
  | .leaf, 0, l, u => ∀ i, l ≤ i → i+1 < u → X i = 0
  | .node j L R, h+1, l, u =>
    Checks D δ X L h l j ∧ Checks D δ X R h j u ∧
    (l < j → j < u → passes δ (distances D L h l j).2 (distances D R h j u).1 (X (j-1)))
  | _, _, _, _ => False

variable {X : ℕ → ℕ}

/-- Completeness, including any shift of the exact prefix ranks. -/
theorem checks_of_exact (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1)) (hv : Tree.Valid r T h l u a)
    (hx : ∀ i, l ≤ i → i+1 < u → r (i+1) = r i + X i) :
    Checks D δ X T h l u := by
  induction T generalizing h l u a with
  | gap => simp [Checks]
  | leaf =>
    cases h with
    | succ h => simp [Tree.Valid] at hv
    | zero =>
      rw [Tree.Valid] at hv
      rw [Checks]
      intro i hil hiu
      have := hx i hil hiu
      rw [hv.2 i hil (by omega), hv.2 (i+1) (by omega) hiu] at this
      omega
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Tree.Valid] at hv
    | succ h =>
      rw [Tree.Valid] at hv
      obtain ⟨hl, hu, hL, hR⟩ := hv
      rw [Checks]
      refine ⟨ihL hL (fun i hi hj => hx i hi (by omega)),
        ihR hR (fun i hi hj => hx i (by omega) hj), fun hjl hju => ?_⟩
      have he := hx (j-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at he
      rw [show X (j-1) = r j - r (j-1) by omega]
      exact (split_passes hD hδ hL hR hjl hju).2

/-- Soundness of the local test for each successive pair of cuts. -/
theorem Checks.step (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1)) (hv : Tree.Valid r T h l u a)
    (hc : Checks D δ X T h l u) {i : ℕ} (hil : l ≤ i) (hiu : i+1 < u) :
    Close δ (X i) ((r (i+1) : ℝ) - r i) := by
  induction T generalizing h l u a with
  | gap =>
    rw [Tree.Valid] at hv
    omega
  | leaf =>
    cases h with
    | succ h => simp [Tree.Valid] at hv
    | zero =>
      rw [Tree.Valid] at hv
      rw [Checks] at hc
      rw [hc i hil hiu, Nat.cast_zero, hv.2 i hil (by omega), hv.2 (i+1) (by omega) hiu, sub_self]
      exact Close.zero _
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Tree.Valid] at hv
    | succ h =>
      rw [Tree.Valid] at hv
      obtain ⟨hl, hu, hL, hR⟩ := hv
      rw [Checks] at hc
      obtain ⟨hcL, hcR, hsplit⟩ := hc
      by_cases hj : i+1 < j
      · exact ihL hL hcL hil hj
      by_cases hi : j ≤ i
      · exact ihR hR hcR hi hiu
      have hjl : l < j := by omega
      have hju : j < u := by omega
      obtain ⟨hm, hp⟩ := split_passes hD hδ hL hR hjl hju
      have hresult := (hsplit hjl hju).close (delta_nonneg hδ) hp
      rw [Nat.cast_sub hm, show j-1 = i by omega, show j = i+1 by omega] at hresult
      exact hresult

/-- The gap factors do not compound. The assertion holds simultaneously
for every subinterval of the node, including an empty one. -/
theorem Checks.interval (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1)) (hv : Tree.Valid r T h l u a)
    (hc : Checks D δ X T h l u) {R : ℕ → ℝ}
    (hr : ∀ i, l ≤ i → i+1 < u → R (i+1) = R i + X i)
    {i j : ℕ} (hil : l ≤ i) (hij : i ≤ j) (hju : j < u) :
    Close δ (R j - R i) ((r j : ℝ) - r i) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [sub_self, sub_self]
    exact Close.zero _
  | succ j hij ih =>
    have hp := Checks.step hD hδ hv hc (show l ≤ j by omega) hju
    have hs := (ih (by omega)).add hp
    rw [hr j (by omega) hju]
    convert hs using 1 <;> ring

/-- Each clipped interval answer incurs additive error at most `δ` at
every positive scale, for every tree that passes the local checks. -/
theorem Checks.answer_dist (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1)) (hv : Tree.Valid r T h l u a)
    (hc : Checks D δ X T h l u) {R : ℕ → ℝ}
    (hr : ∀ i, l ≤ i → i+1 < u → R (i+1) = R i + X i)
    {i j : ℕ} (hil : l ≤ i) (hij : i ≤ j) (hju : j < u) {s : ℝ} (hs : 0 < s) :
    |answer s (R i) (R j) - answer s (r i) (r j)| ≤ δ :=
  (Checks.interval hD hδ hv hc hr hil hij hju).clip_dist (delta_nonneg hδ) hs

/-- Both sides of a cut share the same error bound for each Lipschitz score. -/
theorem Checks.score_dist (hD : 0 < D) (hδ : 1 ≤ δ * 2^(D-1)) (hv : Tree.Valid r T h l u a)
    (hc : Checks D δ X T h l u) {R : ℕ → ℝ}
    (hr : ∀ i, l ≤ i → i+1 < u → R (i+1) = R i + X i)
    {i j k : ℕ} (hil : l ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hku : k < u)
    {s : ℝ} (hs : 0 < s) (F : Score) :
    |F.eval (answer s (R i) (R j)) (answer s (R j) (R k)) -
      F.eval (answer s (r i) (r j)) (answer s (r j) (r k))| ≤ δ := by
  apply (F.lip (clip_mem _) (clip_mem _) (clip_mem _) (clip_mem _)).trans
  exact max_le (Checks.answer_dist hD hδ hv hc hr hil hij (hjk.trans_lt hku) hs)
    (Checks.answer_dist hD hδ hv hc hr (hil.trans hij) hjk hku hs)

end IntervalSums.Truncation
