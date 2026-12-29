/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutVector

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Aggregating the cost of failed updates

Each level-t event contributes an interval of starts that it could have
included incorrectly. The price of all its extra incidences is bounded
using the cumulative mass at the end of its lifetime. We sum these bounds
first over the events of one level, then over all levels, then over the
two reading directions. One normalized price vector works in both
directions, including when some of the original prices are zero.
-/

namespace IntervalSums.CutCharge
open Finset
noncomputable section

/-- At level t, a start at level r has this fraction of its own price. -/
def decay (t r : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((t-r) + (r-t))

theorem decay_nonneg (t r : ℕ) : 0 ≤ decay t r := by
  unfold decay
  positivity

@[simp] theorem decay_self (r : ℕ) : decay r r = 1 := by simp [decay]

theorem decay_next (t r : ℕ) : decay t r ≤ 2 * decay (t+1) r := by
  unfold decay
  have he : (t+1-r) + (r-(t+1)) ≤ ((t-r)+(r-t))+1 := by omega
  have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num) he
  rw [pow_succ] at h
  linarith

private theorem half_sum (n : ℕ) :
    ∑ t ∈ range n, (1/2 : ℝ)^t ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    linarith

/-- The sharper bound subtracts the left tail beyond level zero. -/
theorem sum_decay_sharp (r n : ℕ) :
    ∑ t ∈ range n, decay t r ≤ 3 - (1/2 : ℝ)^r := by
  induction r generalizing n with
  | zero => simpa [decay] using (show ∑ t ∈ range n, (1/2 : ℝ)^t ≤ 3-1 from
      (half_sum n).trans (by norm_num))
  | succ r ih =>
    cases n with
    | zero =>
      rw [sum_range_zero]
      have h : (1/2 : ℝ)^(r+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    | succ n =>
      have hs (t : ℕ) : decay (t+1) (r+1) = decay t r := by
        simp [decay]
      rw [sum_range_succ']
      simp only [hs]
      rw [show decay 0 (r+1) = (1/2 : ℝ)^(r+1) by simp [decay], pow_succ]
      linarith [ih n]

theorem sum_decay (r h : ℕ) : ∑ t ∈ range (h+1), decay t r ≤ 3 :=
  (sum_decay_sharp _ _).trans (sub_le_self _ (by positivity))

variable {I : Type} [Fintype I]

/-- Includes all starts tied at x. -/
def mass (w : I → ℝ) (level start : I → ℕ) (t x : ℕ) : ℝ :=
  ∑ i, if start i ≤ x then w i * decay t (level i) else 0

variable {w : I → ℝ} {level start : I → ℕ}

theorem mass_diff (w : I → ℝ) (level start : I → ℕ) (t : ℕ)
    {v u : ℕ} (hvu : v ≤ u) :
    mass w level start t u - mass w level start t v =
      ∑ i, if v < start i ∧ start i ≤ u then w i * decay t (level i) else 0 := by
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hv : start i ≤ v
  · simp [hv, hv.trans hvu, not_lt.mpr hv]
  · simp [hv, lt_of_not_ge hv]

theorem mass_mono (hw : ∀ i, 0 ≤ w i) (level start : I → ℕ) (t : ℕ)
    {v u : ℕ} (hvu : v ≤ u) :
    mass w level start t v ≤ mass w level start t u := by
  rw [← sub_nonneg, mass_diff w level start t hvu]
  refine sum_nonneg fun i _ => ?_
  split
  · exact mul_nonneg (hw _) (decay_nonneg ..)
  · exact le_rfl

/-- As the hit moves left at the next level, the gap can shrink by
at most a factor of two. -/
theorem gap_next (hw : ∀ i, 0 ≤ w i) (level start : I → ℕ) (t : ℕ)
    {v' v j : ℕ} (hv : v' ≤ v) (hj : v ≤ j) :
    mass w level start t j - mass w level start t v ≤
      2 * (mass w level start (t+1) j - mass w level start (t+1) v') := by
  rw [mass_diff _ _ _ _ hj, mass_diff _ _ _ _ (hv.trans hj), mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi =>
      rw [if_pos (show v' < start i ∧ start i ≤ j from ⟨hv.trans_lt hi.1, hi.2⟩),
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left (decay_next ..) (hw _)
  · apply mul_nonneg (by norm_num)
    split
    · exact mul_nonneg (hw _) (decay_nonneg ..)
    · exact le_rfl

/-- All starts of level t in the interval contribute their full weights. -/
theorem same_level_le (hw : ∀ i, 0 ≤ w i) (S : Finset I)
    {t v u : ℕ} (hvu : v ≤ u)
    (hi : ∀ i ∈ S, level i = t ∧ v < start i ∧ start i ≤ u) :
    ∑ i ∈ S, w i ≤ mass w level start t u - mass w level start t v := by
  rw [mass_diff _ _ _ _ hvu]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := S) ?_)
  · refine sum_le_sum fun i h => ?_
    obtain ⟨he,hl,hr⟩ := hi i h
    simp [he, hl, hr]
  · intro i
    split
    · exact mul_nonneg (hw _) (decay_nonneg ..)
    · exact le_rfl

/-- The local incidence estimate. It is enough to bound the final
threshold if the gap is at least one, since a smaller gap cannot
contain a single extra start of the queried level. -/
theorem incidence_le (hw : ∀ i, 1 ≤ w i) (S : Finset I)
    {t v u : ℕ} (hvu : v ≤ u) {lam R : ℝ} (hlam : 0 ≤ lam)
    (hi : ∀ i ∈ S, level i = t ∧ v < start i ∧ start i ≤ u ∧
      mass w level start t (start i) ≤ R)
    (hr : 1 ≤ mass w level start t u - mass w level start t v →
      R - mass w level start t v ≤ lam * (mass w level start t u - mass w level start t v)) :
    ∑ i ∈ S, w i ≤ lam * (mass w level start t u - mass w level start t v) := by
  have hw' (i : I) := zero_le_one.trans (hw i)
  by_cases hS : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := S.exists_max_image start hS
    have hu := same_level_le hw' S hvu (fun i h =>
      ⟨(hi i h).1, (hi i h).2.1, (hi i h).2.2.1⟩)
    have h1 := (hw j).trans ((single_le_sum (f := w) (fun i _ => hw' i) hj).trans hu)
    apply le_trans _ (hr h1)
    apply le_trans _ (sub_le_sub (hi j hj).2.2.2 le_rfl)
    exact same_level_le hw' S (hi j hj).2.1.le fun i h =>
      ⟨(hi i h).1, (hi i h).2.1, hmax i h⟩
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty]
    exact mul_nonneg hlam (sub_nonneg.mpr (mass_mono hw' level start _ hvu))


/-- Quantities for a single reading direction. The reflected direction
uses the same definitions in reversed coordinates. -/
structure Direction (I : Type) where
  start : I → ℕ
  events : ℕ → Finset ℕ
  lastCut : ℕ → ℕ → ℕ
  extra : ℕ → ℕ → Finset I

namespace Direction

variable (D : Direction I)

/-- Number of lifetimes of level t covering the start, excluding events
at the start itself. -/
def overlap (t : ℕ) (i : I) :=
  ((D.events t).filter fun v => v < D.start i ∧ D.start i ≤ D.lastCut t v).card

def gap (w : I → ℝ) (level : I → ℕ) (t v : ℕ) :=
  mass w level D.start t (D.lastCut t v) - mass w level D.start t v

omit [Fintype I] in
/-- The earliest live event has fewer than cap successors before its
lifetime ends. Every other event covering that start is such a successor. -/
theorem overlap_le {t cap : ℕ} (i : I)
    (h : ∀ v ∈ D.events t,
      ((D.events t).filter fun z => v < z ∧ z ≤ D.lastCut t v).card < cap) :
    D.overlap t i ≤ cap := by
  let S := (D.events t).filter fun v => v < D.start i ∧ D.start i ≤ D.lastCut t v
  change S.card ≤ cap
  by_cases hs : S.Nonempty
  · let v := S.min' hs
    have hv : v ∈ S := S.min'_mem hs
    obtain ⟨he,_,hl⟩ := mem_filter.mp hv
    have hsub : S.erase v ⊆ (D.events t).filter fun z => v < z ∧ z ≤ D.lastCut t v := by
      intro z hz
      obtain ⟨hne, hz'⟩ := mem_erase.mp hz
      obtain ⟨hzE, hzL, _⟩ := mem_filter.mp hz'
      have hle : v ≤ z := S.min'_le z hz'
      exact mem_filter.mpr ⟨hzE, lt_of_le_of_ne hle hne.symm, hzL.le.trans hl⟩
    rw [← card_erase_add_one hv]
    exact Nat.succ_le_of_lt ((card_le_card hsub).trans_lt (h v he))
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- Swap the sum over events and the sum over starts. -/
theorem sum_gap (w : I → ℝ) (level : I → ℕ) (t : ℕ)
    (hlast : ∀ v ∈ D.events t, v ≤ D.lastCut t v) :
    ∑ v ∈ D.events t, D.gap w level t v =
      ∑ i, D.overlap t i * (w i * decay t (level i)) := by
  calc
    _ = ∑ v ∈ D.events t, ∑ i,
          if v < D.start i ∧ D.start i ≤ D.lastCut t v
          then w i * decay t (level i) else 0 :=
      sum_congr rfl fun v h => mass_diff _ _ _ _ (hlast v h)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      unfold overlap
      rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- At most K lifetimes per start and level, summed with the dyadic weights. -/
theorem total_gap_le (hw : ∀ i, 0 ≤ w i) (level : I → ℕ) (h K : ℕ)
    (hlast : ∀ t ≤ h, ∀ v ∈ D.events t, v ≤ D.lastCut t v)
    (hcover : ∀ t ≤ h, ∀ i, D.overlap t i ≤ K) :
    ∑ t ∈ range (h+1), ∑ v ∈ D.events t, D.gap w level t v ≤
      3 * K * ∑ i, w i := by
  calc
    _ ≤ ∑ t ∈ range (h+1), ∑ i, (K : ℝ) * (w i * decay t (level i)) := by
      refine sum_le_sum fun t ht => ?_
      have hth : t ≤ h := Nat.le_of_lt_succ (mem_range.mp ht)
      rw [D.sum_gap w level t (hlast t hth)]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hcover t hth i)) (mul_nonneg (hw _) (decay_nonneg ..))
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum, ← mul_sum]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_decay (level i) h) (hw i))
        (Nat.cast_nonneg K)).trans_eq (by ring)

variable [DecidableEq I]

/-- Count a given event at most once per query across its lifetime. -/
def incidences (h : ℕ) (i : I) :=
  ∑ t ∈ range (h+1), ∑ v ∈ D.events t, if i ∈ D.extra t v then 1 else 0

theorem sum_incidences (w : I → ℝ) (h : ℕ) :
    ∑ i, w i * (D.incidences h i : ℝ) =
      ∑ t ∈ range (h+1), ∑ v ∈ D.events t, ∑ i ∈ D.extra t v, w i := by
  simp only [incidences, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, mul_sum,
    mul_ite, mul_zero, mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter]
  simp

/-- Hypotheses kept local to one event, one start or one query.
The last inequality is the entry and exit bound from CutCounters. -/
structure Bounds (w : I → ℝ) (level : I → ℕ) (h K : ℕ) (lam : ℝ) (f : I → ℕ) : Prop where
  last : ∀ t ≤ h, ∀ v ∈ D.events t, v ≤ D.lastCut t v
  cover : ∀ t ≤ h, ∀ i, D.overlap t i ≤ K
  localPrice : ∀ t ≤ h, ∀ v ∈ D.events t, ∑ i ∈ D.extra t v, w i ≤ lam * D.gap w level t v
  tests : ∀ i, f i ≤ 2 * D.incidences h i

/-- Construct the local bounds from the per-level cap and the final
rounded threshold at each event. No assumptions on rates at other
levels are needed beyond the common upper bound K. -/
theorem bounds_of_thresholds {w : I → ℝ} (hw : ∀ i, 1 ≤ w i)
    {lam : ℝ} (hlam : 0 ≤ lam) {h K : ℕ} {f : I → ℕ}
    (cap : ℕ → ℕ) (R : ℕ → ℕ → ℝ)
    (hcap : ∀ t ≤ h, cap t ≤ K)
    (hlast : ∀ t ≤ h, ∀ v ∈ D.events t, v ≤ D.lastCut t v)
    (hlife : ∀ t ≤ h, ∀ v ∈ D.events t,
      ((D.events t).filter fun z => v < z ∧ z ≤ D.lastCut t v).card < cap t)
    (hi : ∀ t ≤ h, ∀ v ∈ D.events t, ∀ i ∈ D.extra t v,
      level i = t ∧ v < D.start i ∧ D.start i ≤ D.lastCut t v ∧
        mass w level D.start t (D.start i) ≤ R t v)
    (hr : ∀ t ≤ h, ∀ v ∈ D.events t, 1 ≤ D.gap w level t v →
      R t v - mass w level D.start t v ≤ lam * D.gap w level t v)
    (htests : ∀ i, f i ≤ 2 * D.incidences h i) :
    D.Bounds w level h K lam f where
  last := hlast
  cover t ht i := (D.overlap_le i (hlife t ht)).trans (hcap t ht)
  localPrice t ht v hv := incidence_le hw _ (hlast t ht v hv) hlam
    (hi t ht v hv) (hr t ht v hv)
  tests := htests

theorem price_le (hw : ∀ i, 0 ≤ w i) {lam : ℝ} (hlam : 0 ≤ lam)
    {h K : ℕ} {f : I → ℕ} (H : D.Bounds w level h K lam f) :
    ∑ i, w i * (f i : ℝ) ≤ 6 * lam * K * ∑ i, w i := by
  calc
    _ ≤ ∑ i, w i * (2 * (D.incidences h i : ℝ)) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      exact_mod_cast H.tests i
    _ = 2 * (∑ t ∈ range (h+1), ∑ v ∈ D.events t, ∑ i ∈ D.extra t v, w i) := by
      rw [← D.sum_incidences w h, mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm ..
    _ ≤ 2 * (lam * (∑ t ∈ range (h+1), ∑ v ∈ D.events t, D.gap w level t v)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simp only [mul_sum]
      exact sum_le_sum fun t ht => sum_le_sum (H.localPrice t (Nat.le_of_lt_succ (mem_range.mp ht)))
    _ ≤ _ := by
      have hb := D.total_gap_le hw level h K H.last H.cover
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hlam)
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end Direction

variable [DecidableEq I] {h K : ℕ} {lam ρ : ℝ} {left right : Direction I}
  {f g : I → ℕ}

/-- The weighted failure hypothesis used by CutVector.approximation_of_counts. -/
theorem both_directions (hw : ∀ i, 0 ≤ w i) (hlam : 0 ≤ lam)
    (F : left.Bounds w level h K lam f) (G : right.Bounds w level h K lam g) :
    ∑ i, w i * ((f i + g i : ℕ) : ℝ) ≤ 12 * lam * K * ∑ i, w i := by
  simp only [Nat.cast_add, mul_add, sum_add_distrib]
  exact (add_le_add (left.price_le hw hlam F) (right.price_le hw hlam G)).trans_eq (by ring)

/-- Integer weights after scaling any nonnegative prices to total one.
The definition is total even if all the original prices are zero. -/
def prices (ω : I → ℝ) (i : I) : ℝ :=
  CutVector.copies (fun j => ω j / (∑ k, ω k)) i

omit [DecidableEq I] in
theorem prices_one (ω : I → ℝ) (i : I) : 1 ≤ prices ω i := by
  unfold prices CutVector.copies
  exact_mod_cast (le_max_left (1 : ℕ) _)

/-- Account for the normalization loss of at most two and both reading
directions. No bound on the ratio of positive prices is needed. -/
theorem counter_price (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    (hlam : 0 ≤ lam) (hρ : 24 * lam * K ≤ ρ)
    (F : left.Bounds (prices ω) level h K lam f)
    (G : right.Bounds (prices ω) level h K lam g) :
    ∑ i, ω i * ((f i + g i : ℕ) : ℝ) ≤ ρ * ∑ i, ω i := by
  have hw : 0 ≤ ∑ i, ω i := sum_nonneg fun i _ => hω i
  rcases hw.eq_or_lt with hz | hp
  · have he := (sum_eq_zero_iff_of_nonneg (s := univ) (f := ω)
      (fun i _ => hω i)).mp hz.symm
    rw [← hz, mul_zero, sum_eq_zero (fun i hi => by rw [he i hi, zero_mul])]
  haveI : Nonempty I := by
    by_contra! hno
    simp at hp
  let μ i := ω i / ∑ j, ω j
  have hn : ∀ i, 0 ≤ μ i := fun i => div_nonneg (hω i) hp.le
  have hs : ∑ i, μ i = 1 := by
    unfold μ
    rw [← sum_div, div_self hp.ne']
  have hb := both_directions (fun i => zero_le_one.trans (prices_one ω i)) hlam F G
  have hc := CutVector.of_copies (fun i => f i + g i) (by positivity : 0 ≤ 12 * lam * K)
    hn hs hb
  have hm : 2 * (12 * lam * K) ≤ ρ := by linarith
  apply (div_le_iff₀ hp).mp
  rw [sum_div]
  simp only [μ, div_mul_eq_mul_div] at hc
  exact hc.trans hm

end
end IntervalSums.CutCharge
