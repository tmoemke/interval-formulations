/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCounters
public import IntervalSums.AnchorMean
public import IntervalSums.Lift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Several counts at a cut

A path of the expanded graph projects to one original path and reports a
score at every address. A failed counter test is charged to its entire
query. A single bound on the mean charge controls the maximum over
addresses *within* each query, in both directions of the approximation.

The witnesses here are paths, not a claim about their number. A compact
graph or flow description must realize these hypotheses separately.
-/
namespace IntervalSums.CutVector

open Finset Mixed Lift
noncomputable section

variable {X Y I D E : Type}

/-- The two score bounds use the same path and hence the same arc at the cut.
The count of failures includes all coordinates and both directions. -/
def ReadBound (query : D → I) (bad : X → I → ℕ) (τ : ℝ)
    (v u : X → D → ℝ) : Prop :=
  ∀ x d, |v x d - u x d| ≤ if bad x (query d) = 0 then τ else 1

variable {query : D → I} {bad : X → I → ℕ} {τ ε : ℝ} {v u : X → D → ℝ}

theorem ReadBound.symm (h : ReadBound query bad τ v u) :
    ReadBound query bad τ u v := by
  intro x d
  rw [abs_sub_comm]
  exact h x d

/-- Sufficient local hypotheses for vector scores. The coordinate type may
index both the direction and the resource. The function can depend on the
current arc, which must be shared between its two evaluations. -/
theorem of_lipschitz {K A : Type} (query : D → I) (bad : X → I → ℕ)
    (score : D → A → (K → ℝ) → ℝ) (arc : X → D → A)
    (a b : X → D → K → ℝ) (hτ : 0 ≤ τ)
    (lip : ∀ d c r s t, 0 ≤ t →
      (∀ j, r j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ j, |r j - s j| ≤ t) → |score d c r - score d c s| ≤ t)
    (ha : ∀ x d j, a x d j ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ x d j, b x d j ∈ Set.Icc (0 : ℝ) 1)
    (good : ∀ x d, bad x (query d) = 0 → ∀ j, |a x d j - b x d j| ≤ τ) :
    ReadBound query bad τ (fun x d => score d (arc x d) (a x d))
      (fun x d => score d (arc x d) (b x d)) := by
  intro x d
  split
  · exact lip d _ _ _ _ hτ (ha x d) (hb x d) (good x d ‹_›)
  · apply lip d _ _ _ _ zero_le_one (ha x d) (hb x d)
    intro j
    rw [abs_le]
    constructor <;> linarith [(ha x d j).1, (ha x d j).2, (hb x d j).1, (hb x d j).2]

variable [Fintype I] [Fintype D]

/-- The extra row of the lifted path formulation. -/
def charge (μ : I → ℝ) (bad : X → I → ℕ) (x : X) : ℝ := ∑ i, μ i * bad x i

def budgetLift (μ : I → ℝ) (bad : X → I → ℕ) (b : ℝ) : Lift X Unit where
  row _ := charge μ bad
  rhs _ := b

omit [Fintype I] in
theorem ReadBound.local_moment (h : ReadBound query bad τ v u) (hτ : 0 ≤ τ)
    (P : ℕ) (x : X) (i : I) :
    delta query (v x - u x) i ^ P ≤ τ ^ P + bad x i := by
  have he : delta query (v x - u x) i ≤ if bad x i = 0 then τ else 1 := by
    refine delta_le query (by split <;> positivity) fun d hd => ?_
    simpa only [Pi.sub_apply,hd] using h x d
  apply (pow_le_pow_left₀ (delta_nonneg query _ _) he P).trans
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rw [one_pow]
    have hb : (1 : ℝ) ≤ bad x i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ‹_›
    exact hb.trans (le_add_of_nonneg_left (pow_nonneg hτ _))

variable {μ : I → ℝ} {P : ℕ}

theorem ReadBound.path_moment (h : ReadBound query bad τ v u) (hτ : 0 ≤ τ)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (P : ℕ) (x : X) :
    ∑ i, μ i * delta query (v x - u x) i ^ P ≤ τ ^ P + charge μ bad x := by
  apply (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h.local_moment hτ P x i) (hμ i))).trans_eq
  simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul, charge]

variable [Fintype X] [AddCommGroup E] [Module ℝ E]

/-- The maximum is taken after averaging the address scores. -/
theorem mean_moment (e : X → E) (h : ReadBound query bad τ v u) (hτ : 0 ≤ τ)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hP : 0 < P)
    {b : ℝ} {π : X → ℝ} (hπ : (budgetLift μ bad b).Feasible π) :
    ∑ i, μ i * delta query
      ((mean π (fun x => (e x, v x))).2 - (mean π (fun x => (e x, u x))).2) i ^ P
      ≤ τ ^ P + b := by
  let z x i := delta query (v x - u x) i
  have hz x i : 0 ≤ z x i := delta_nonneg query _ _
  have row i : delta query
      ((mean π (fun x => (e x, v x))).2 - (mean π (fun x => (e x, u x))).2) i ^ P
      ≤ ∑ x, π x * z x i ^ P := by
    have hj := Anchor.power_mean hP univ π (fun x => z x i)
      (fun x _ => hπ.nonneg x) (fun x _ => hz x i) hπ.total.le
    rw [one_pow, one_mul] at hj
    refine le_trans (pow_le_pow_left₀ (delta_nonneg query _ _) ?_ P) hj
    refine delta_le query (sum_nonneg fun x _ => mul_nonneg (hπ.nonneg x) (hz x i)) ?_
    intro d hd
    apply ((budgetLift μ bad b).mean_dist hπ e v u d).trans
    subst i
    exact sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (abs_le_delta query (v x - u x) d) (hπ.nonneg x)
  apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (row i) (hμ i))).trans
  calc
    _ = ∑ x, π x * ∑ i, μ i * z x i ^ P := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ x, π x * (τ ^ P + charge μ bad x) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h.path_moment hτ hμ hs P x) (hπ.nonneg x)
    _ ≤ _ := by
      rw [show (∑ x, π x * (τ ^ P + charge μ bad x)) =
          τ ^ P + ∑ x, π x * charge μ bad x by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hπ.total, one_mul]]
      exact add_le_add le_rfl (hπ.bound ())


variable [Nonempty I]

/-- Every feasible distribution has mixed score error at most ε for
every real norm exponent at most the positive integer moment order. -/
theorem mean_primal (e : X → E) (h : ReadBound query bad τ v u) (hτ : 0 ≤ τ)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hP : 0 < P)
    {p : Exponent} (hp : Anchor.AtMost P p)
    {b : ℝ} (hε : 0 ≤ ε) (hb : τ ^ P + b ≤ ε ^ P)
    (π : X → ℝ) (hπ : (budgetLift μ bad b).Feasible π) :
    primal query μ p
      ((mean π (fun x => (e x, v x))).2 - (mean π (fun x => (e x, u x))).2) ≤ ε :=
  Anchor.outer_of_moment hμ hs (delta_nonneg query _) hp hε
    ((mean_moment e h hτ hμ hs hP hπ).trans hb)

/-- Exact marginals in both directions. Each original path has a
single low-charge extension over the same arcs. Conversely, all
extended paths, even high-charge paths, project to original paths. -/
theorem approximation (e : Y → E) (score : Y → D → ℝ) (forget : X → Y)
    (h : ReadBound query bad τ (score ∘ forget) u) (hτ : 0 ≤ τ)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hP : 0 < P)
    {p : Exponent} (hp : Anchor.AtMost P p)
    {b : ℝ} (hε : 0 ≤ ε) (hb : τ ^ P + b ≤ ε ^ P)
    (witness : ∀ y, ∃ x, forget x = y ∧ charge μ bad x ≤ b) :
    Approx query μ p ε (convexHull ℝ (Set.range (fun y => (e y, score y))))
      ((budgetLift μ bad b).proj (fun x => (e (forget x), u x))) := by
  let L := budgetLift μ bad b
  have ht : L.proj (fun x => (e (forget x), score (forget x))) =
      convexHull ℝ (Set.range (fun y => (e y, score y))) := by
    apply L.exact_of_columns (fun y => (e y, score y)) forget
    intro y
    obtain ⟨x, hx, hc⟩ := witness y
    subst y
    exact L.of_column x (fun _ => hc) ((fun y => (e y, score y)) ∘ forget)
  rw [← ht]
  constructor
  · exact L.partners (e ∘ forget) (score ∘ forget) u
      (fun z z' => primal query μ p (z - z') ≤ ε)
      (mean_primal (e ∘ forget) h hτ hμ hs hP hp hε hb)
  · exact L.partners (e ∘ forget) u (score ∘ forget)
      (fun z z' => primal query μ p (z - z') ≤ ε)
      (mean_primal (e ∘ forget) h.symm hτ hμ hs hP hp hε hb)

/-- The choice of precision and failure budget in the cut theorem. -/
theorem quarter_budget {P : ℕ} (hP : 0 < P) (hτ : 0 ≤ τ) (hs : τ ≤ ε / 4) :
    τ ^ P + (ε / 4) ^ P ≤ ε ^ P := by
  have hh := hτ.trans hs
  calc
    _ ≤ (ε / 4) ^ P + (ε / 4) ^ P := add_le_add (pow_le_pow_left₀ hτ hs _) le_rfl
    _ = 2 * (ε / 4) ^ P := by ring
    _ ≤ (4 : ℝ) ^ P * (ε / 4) ^ P := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hh _)
      exact le_trans (by norm_num : (2 : ℝ) ≤ 4 ^ (1 : ℕ))
        (pow_le_pow_right₀ (by norm_num) hP)
    _ = ε ^ P := by rw [← mul_pow]; ring


/-- Round query probabilities up to integral multiplicities. -/
def copies (μ : I → ℝ) (i : I) := max 1 ⌈(Fintype.card I : ℝ) * μ i⌉₊

omit [Nonempty I] in
theorem copies_le (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) :
    (∑ i, (copies μ i : ℝ)) ≤ 2 * Fintype.card I := by
  calc
    _ ≤ ∑ i, ((Fintype.card I : ℝ) * μ i + 1) := by
      refine sum_le_sum fun i _ => ?_
      have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) (hμ i)
      rw [copies, Nat.cast_max, Nat.cast_one]
      exact max_le (le_add_of_nonneg_left hn) (Nat.ceil_lt_add_one hn).le
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hs]; simp; ring

/-- An unweighted failure estimate on the copies yields a weighted bound
without a factor depending on the smallest nonzero weight. -/
theorem of_copies (f : I → ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    (h : ∑ i, (copies μ i : ℝ) * f i ≤ b * ∑ i, (copies μ i : ℝ)) :
    ∑ i, μ i * f i ≤ 2 * b := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ ∑ i, (copies μ i : ℝ) * f i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by
        rw [← mul_assoc]
        rw [copies, Nat.cast_max]
        exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (le_max_right ..))
          (Nat.cast_nonneg _)
    _ ≤ _ := h.trans ((mul_le_mul_of_nonneg_left (copies_le hμ hs) hb).trans_eq (by ring))

/-- Sum across sequences before charging a query. -/
theorem coordinate_charge {K : Type} [Fintype K] (f : K → I → ℕ)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (h : ∀ k, ∑ i, (copies μ i : ℝ) * f k i ≤
      12 * lam * L * ∑ i, (copies μ i : ℝ)) :
    ∑ i, μ i * ((∑ k, f k i : ℕ) : ℝ) ≤
      24 * Fintype.card K * lam * L := by
  simp only [Nat.cast_sum, mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun k _ =>
    of_copies (f k) (by positivity) hμ hs (h k))).trans_eq
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- A signed objective with an arbitrary exact path term. -/
def value (w : D → ℝ) (c : ℝ) (z : D → ℝ) := c + ∑ d, w d * z d

omit [Fintype X] [Nonempty I] in
theorem ReadBound.value_error (h : ReadBound query bad τ v u) (hτ : 0 ≤ τ)
    (x : X) (w : D → ℝ) (c : ℝ) :
    |value w c (v x) - value w c (u x)| ≤
      τ * mass w + charge (alpha query w) bad x := by
  unfold value
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ d, |w d| * (τ + (bad x (query d) : ℝ)) := by
      refine sum_le_sum fun d _ => ?_
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (h x d).trans
      split
      · exact le_add_of_nonneg_right (by positivity)
      · have hb : (1 : ℝ) ≤ bad x (query d) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr ‹_›
        exact hb.trans (le_add_of_nonneg_left hτ)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      rw [Mixed.group query w (fun i => (bad x i : ℝ)), mul_comm _ τ]
      rfl

omit [Fintype X] [Nonempty I] in
/-- Proportional weights turn the linear failure penalty into the
unnormalized one. No division is required in the maximization. -/
theorem charge_proportional (w : D → ℝ) (hμ : ∀ i, mass w * μ i = alpha query w i)
    (bad : X → I → ℕ) (x : X) :
    mass w * charge μ bad x = charge (alpha query w) bad x := by
  unfold charge
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc, hμ]

omit [Fintype X] [Nonempty I] in
/-- Path maximization needs no auxiliary LP. The penalty handles all
signs and also covers objectives with zero total score weight. -/
theorem penalized_best (cost : Y → ℝ) (score : Y → D → ℝ) (forget : X → Y)
    (w : D → ℝ) (h : ReadBound query bad τ (score ∘ forget) u)
    (hτ : 0 ≤ τ) (hs : τ ≤ ε / 4)
    (witness : ∀ y, ∃ x, forget x = y ∧
      charge (alpha query w) bad x ≤ ε / 4 * mass w)
    (x : X) (best : ∀ z,
      value w (cost (forget z)) (u z) - charge (alpha query w) bad z ≤
      value w (cost (forget x)) (u x) - charge (alpha query w) bad x)
    (y : Y) :
    value w (cost y) (score y) - ε * mass w ≤
      value w (cost (forget x)) (score (forget x)) := by
  obtain ⟨z, rfl, hz⟩ := witness y
  have hx := abs_le.mp (h.value_error hτ x w (cost (forget x)))
  have hy := abs_le.mp (h.value_error hτ z w (cost (forget z)))
  simp only [Function.comp_apply] at hx hy
  linarith only [hx.1, hy.2, hz, best z, mul_le_mul_of_nonneg_right hs (mass_nonneg w)]


/-- The parameter specialization of the two-sided transfer. Failure
counts for the different coordinates need not be independent. -/
theorem approximation_of_counts {K : Type} [Fintype K]
    (e : Y → E) (score : Y → D → ℝ) (forget : X → Y) (f : X → K → I → ℕ)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hP : 0 < P)
    {p : Exponent} (hp : Anchor.AtMost P p)
    {lam L : ℝ} (hε : 0 < ε) (hL : 8 / ε ≤ L) (hlam : 0 ≤ lam)
    (hb : 24 * Fintype.card K * lam * L ≤ (ε / 4) ^ P)
    (read : ReadBound query (fun x i => ∑ k, f x k i) (2 / L) (score ∘ forget) u)
    (witness : ∀ y, ∃ x, forget x = y ∧
      ∀ k, ∑ i, (copies μ i : ℝ) * f x k i ≤
        12 * lam * L * ∑ i, (copies μ i : ℝ)) :
    Approx query μ p ε (convexHull ℝ (Set.range (fun y => (e y, score y))))
      ((budgetLift μ (fun x i => ∑ k, f x k i) ((ε / 4) ^ P)).proj
        (fun x => (e (forget x), u x))) := by
  have pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have prec : 2 / L ≤ ε / 4 := by
    rw [div_le_iff₀ pos]
    linarith [(div_le_iff₀ hε).mp hL]
  apply approximation e score forget read (by positivity) hμ hs hP hp hε.le
    (quarter_budget hP (by positivity) prec)
  intro y
  obtain ⟨x, hx, hc⟩ := witness y
  exact ⟨x, hx, (coordinate_charge (f x) hμ hs hlam pos.le hc).trans hb⟩

/-! ## From passing update tests to the coordinate bounds -/

open CutCounters

/-- Truncating the underlying count at a cap large enough to saturate
the score (or above the count itself) leaves the clipped value unchanged. -/
theorem clip_cap {s : ℝ} {cap n : ℕ} (hs : 0 < s) (h : s ≤ cap ∨ n ≤ cap) :
    clip ((min cap n : ℕ) / s) = clip (n / s) := by
  by_cases hn : n ≤ cap
  · rw [min_eq_right hn]
  have hsc : s ≤ cap := h.resolve_right hn
  have hle := le_of_not_ge hn
  rw [min_eq_left hle, clip_eq_one ((one_le_div hs).mpr hsc)]
  exact (clip_eq_one ((one_le_div hs).mpr (hsc.trans (Nat.cast_le.mpr hle)))).symm

/-- A unit stride has zero rounding error, even at very small scales. -/
theorem clip_stride {s τ : ℝ} {stride t a : ℕ} (hs : 0 < s) (hτ : 0 ≤ τ)
    (hstep : stride = 1 ∨ (stride : ℝ) ≤ τ * s)
    (h₁ : a < t + stride) (h₂ : t < a + stride) :
    |clip (t / s) - clip (a / s)| ≤ τ := by
  rcases hstep with h|h
  · have eq : t = a := by omega
    simpa [eq] using hτ
  apply (clip_dist _ _).trans
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  apply le_trans _ h
  have ha : (a : ℝ) < t + (stride : ℝ) := by exact_mod_cast h₁
  have hb : (t : ℝ) < a + (stride : ℝ) := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith


/-- Both sides of a cut satisfy the coordinate bound. The disjunctions
on the caps also cover scales beyond the length of the event stream. -/
theorem coordinate_error {s τ : ℝ} {a b j stride Q : ℕ} (e : ℕ → Bool)
    (A B : ℕ → ℕ) (hs : 0 < s) (hτ : 0 ≤ τ) (hd : 0 < stride)
    (hstep : stride = 1 ∨ (stride : ℝ) ≤ τ * s)
    (hcap : s ≤ ((stride * Q : ℕ) : ℝ) ∨ prefixCount e b ≤ stride * Q)
    (hz : rowFailures Q (prefixCount (hits stride e)) A B a b = 0)
    (ha : a ≤ j) (hb : j ≤ b) :
    |clip (((prefixCount e j - prefixCount e a : ℕ) : ℝ) / s) -
      clip (((stride * A j : ℕ) : ℝ) / s)| ≤ τ ∧
    |clip (((prefixCount e b - prefixCount e j : ℕ) : ℝ) / s) -
      clip (((stride * B j : ℕ) : ℝ) / s)| ≤ τ := by
  obtain ⟨hl,hl',hr,hr'⟩ := zero_failure_error hd e hz ha hb
  have cl : s ≤ ((stride * Q : ℕ) : ℝ) ∨ prefixCount e j - prefixCount e a ≤ stride * Q :=
    hcap.imp_right fun h => (Nat.sub_le ..).trans ((prefixCount_mono e hb).trans h)
  have cr : s ≤ ((stride * Q : ℕ) : ℝ) ∨ prefixCount e b - prefixCount e j ≤ stride * Q :=
    hcap.imp_right fun h => (Nat.sub_le ..).trans h
  rw [← clip_cap hs cl, ← clip_cap hs cr]
  exact ⟨clip_stride hs hτ hstep hl hl', clip_stride hs hτ hstep hr hr'⟩


/-! ## Exact counter tests and uniform approximation -/

/-- No budget inequality is needed when every retained path passes all
counter tests. The same estimate works for any mixed norm. -/
theorem mean_uniform (e : X → E) (h : ReadBound query bad τ v u)
    (passes : ∀ x i, bad x i = 0) (hτ : 0 ≤ τ)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (p : Exponent)
    {C : Type} {L : Lift X C} (π : X → ℝ) (hπ : L.Feasible π) :
    primal query μ p
      ((mean π (fun x => (e x, v x))).2 - (mean π (fun x => (e x, u x))).2) ≤ τ := by
  apply primal_le_uniform query hμ hs p hτ
  intro d
  apply (L.mean_dist hπ e v u d).trans
  calc
    _ ≤ ∑ x, π x * τ := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (by simpa only [passes, if_true] using h x d) (hπ.nonneg x)
    _ = _ := by rw [← sum_mul, hπ.total, one_mul]

/-- The second construction uses only the simplex on surviving paths.
Its projection is the simultaneous vector approximation even in the
maximum norm. Every surviving path may have its own original path. -/
theorem approximation_uniform (e : Y → E) (score : Y → D → ℝ) (forget : X → Y)
    (h : ReadBound query bad τ (score ∘ forget) u)
    (passes : ∀ x i, bad x i = 0) (hτ : 0 ≤ τ)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (p : Exponent)
    (witness : Function.Surjective forget) :
    Approx query μ p τ (convexHull ℝ (Set.range (fun y => (e y, score y))))
      ((simplex X).proj (fun x => (e (forget x), u x))) := by
  let L := simplex X
  have ht : L.proj (fun x => (e (forget x), score (forget x))) =
      convexHull ℝ (Set.range (fun y => (e y, score y))) := by
    apply L.exact_of_columns (fun y => (e y, score y)) forget
    intro y
    obtain ⟨x, rfl⟩ := witness y
    exact L.of_column x (fun t => t.elim) ((fun y => (e y, score y)) ∘ forget)
  rw [← ht]
  constructor
  · exact L.partners (e ∘ forget) (score ∘ forget) u
      (fun z z' => primal query μ p (z - z') ≤ τ)
      (mean_uniform (e ∘ forget) h passes hτ hμ hs p)
  · exact L.partners (e ∘ forget) u (score ∘ forget)
      (fun z z' => primal query μ p (z - z') ≤ τ)
      (mean_uniform (e ∘ forget) h.symm passes hτ hμ hs p)

/-- The counter update works on the original layers even when one
arc contributes many events. Its hit prefix is the floor of the exact
prefix divided by the stride. -/
theorem grouped_coordinate_error {s τ : ℝ} {a b j stride Q : ℕ}
    {r : ℕ → ℕ} (hmono : CutCounters.Nondecreasing r)
    (A B : ℕ → ℕ) (hs : 0 < s) (hτ : 0 ≤ τ) (hd : 0 < stride)
    (hstep : stride = 1 ∨ (stride : ℝ) ≤ τ * s)
    (hcap : s ≤ ((stride * Q : ℕ) : ℝ) ∨ r b ≤ stride * Q)
    (hz : rowFailures Q (fun i => r i / stride) A B a b = 0)
    (ha : a ≤ j) (hb : j ≤ b) :
    |clip (((r j - r a : ℕ) : ℝ) / s) -
      clip (((stride * A j : ℕ) : ℝ) / s)| ≤ τ ∧
    |clip (((r b - r j : ℕ) : ℝ) / s) -
      clip (((stride * B j : ℕ) : ℝ) / s)| ≤ τ := by
  have hm : CutCounters.Nondecreasing (fun i => r i / stride) := by
    intro i j h
    exact Nat.div_le_div_right (hmono h)
  obtain ⟨hl,hr⟩ := exact_at_cut hm hz ha hb
  have cl : s ≤ ((stride * Q : ℕ) : ℝ) ∨ r j - r a ≤ stride * Q :=
    hcap.imp_right fun h => (Nat.sub_le ..).trans ((hmono hb).trans h)
  have cr : s ≤ ((stride * Q : ℕ) : ℝ) ∨ r b - r j ≤ stride * Q :=
    hcap.imp_right fun h => (Nat.sub_le ..).trans h
  rw [← clip_cap hs cl, ← clip_cap hs cr, hl, hr]
  have h₁ := stride_error hd Q (r a) (r j)
  have h₂ := stride_error hd Q (r j) (r b)
  exact ⟨clip_stride hs hτ hstep h₁.1 h₁.2, clip_stride hs hτ hstep h₂.1 h₂.2⟩


/-- The counter lemma permits arbitrary nonnegative prices, even when
their sum vanishes. The integer-weight estimate is only needed in the
positive-total case. -/
theorem priced_charge (f : I → ℕ) (ω : I → ℝ) (hω : ∀ i, 0 ≤ ω i)
    {lam L ρ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hρ : 24 * lam * L ≤ ρ)
    (h : 0 < ∑ i, ω i →
      let w := copies (fun i => ω i / ∑ j, ω j)
      ∑ i, (w i : ℝ) * f i ≤ 12 * lam * L * ∑ i, (w i : ℝ)) :
    ∑ i, ω i * f i ≤ ρ * ∑ i, ω i := by
  have hn : 0 ≤ ∑ i, ω i := sum_nonneg fun i _ => hω i
  rcases hn.eq_or_lt with hz | hp
  · have hh : ∀ i, ω i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => hω j)).mp hz.symm i (mem_univ i)
    simp [hh]
  · have hs : ∑ i, ω i / (∑ j, ω j) = 1 := by rw [← sum_div, div_self hp.ne']
    have ht := of_copies f (by positivity : 0 ≤ 12 * lam * L)
      (fun i => div_nonneg (hω i) hn) hs (h hp)
    simp only [div_mul_eq_mul_div, ← sum_div] at ht
    apply (div_le_iff₀ hp).mp
    exact ht.trans (by linarith)

/-- When L = 2^l and H = 2^t, a level needs at most L positions.
A unit stride is allowed at small levels. -/
theorem dyadic_caps (t l : ℕ) :
    (2 : ℕ) ^ (t - l) * 2 ^ min t l = 2 ^ t ∧
      (2 : ℕ) ^ min t l ≤ 2 ^ l := by
  constructor
  · rw [← pow_add, show t - l + min t l = t by omega]
  · exact Nat.pow_le_pow_right (by decide) (min_le_right t l)

/-- Choose the level for the clamped scale. If the original scale is
above all counts, the cap only needs to cover every prefix. -/
theorem dyadic_coordinate_error {s : ℝ} {a b j t l : ℕ}
    {r : ℕ → ℕ} (hmono : CutCounters.Nondecreasing r)
    (A B : ℕ → ℕ) (hs : 0 < s) (hsmall : t ≤ l ∨ (2 : ℝ)^t ≤ 2 * s)
    (hlarge : s ≤ (2 : ℝ)^t ∨ r b ≤ 2 ^ t)
    (hz : rowFailures (2 ^ min t l) (fun i => r i / 2 ^ (t - l)) A B a b = 0)
    (ha : a ≤ j) (hb : j ≤ b) :
    |clip (((r j - r a : ℕ) : ℝ) / s) -
      clip (((2 ^ (t - l) * A j : ℕ) : ℝ) / s)| ≤ 2 / 2 ^ l ∧
    |clip (((r b - r j : ℕ) : ℝ) / s) -
      clip (((2 ^ (t - l) * B j : ℕ) : ℝ) / s)| ≤ 2 / 2 ^ l := by
  apply grouped_coordinate_error hmono A B hs (by positivity) (by positivity) _ _ hz ha hb
  · by_cases htl : t ≤ l
    · left
      simp [Nat.sub_eq_zero_of_le htl]
    · right
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ l),
        Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel (le_of_not_ge htl)]
      exact hsmall.resolve_left htl
  · rw [(dyadic_caps t l).1, Nat.cast_pow, Nat.cast_ofNat]
    exact hlarge

end
end IntervalSums.CutVector
