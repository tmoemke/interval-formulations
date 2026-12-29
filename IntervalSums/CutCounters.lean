/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Std

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Capped counters on the two sides of a cut

An interval (a,b] contains steps a+1 through b. The counters at cut j include
step j on the left and exclude it on the right. We also use the cut a itself,
with forward count zero. The first update at step a+1 therefore initializes
the left counter, and the reverse update at that step gives the right count
at the initial cut.

A trace counts every failed equality separately. For a witness produced by
rounding, each extra hit may persist through many steps. Only its entry and
exit need to be charged. An extra incidence is represented by its interval
of presence in the reading direction.
-/

namespace IntervalSums.CutCounters

/-- Prefix counts on positive positions. The value at position 0 is ignored. -/
def prefixCount (event : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => prefixCount event j + (event (j+1)).toNat

/-- Every stride-th event contributes one hit. -/
def hits (stride : Nat) (event : Nat → Bool) (j : Nat) : Bool :=
  event j && decide (stride ∣ prefixCount event j)

theorem prefix_hits (stride : Nat) (event : Nat → Bool) (j : Nat) :
    prefixCount (hits stride event) j = prefixCount event j / stride := by
  induction j with
  | zero => simp [prefixCount]
  | succ j ih =>
    rw [prefixCount, ih, hits, prefixCount]
    cases he : event (j+1) with
    | false => simp
    | true =>
      simp only [Bool.true_and, Bool.toNat_true, Nat.succ_div]
      split <;> simp_all

theorem hits_nested {s t : Nat} (h : s ∣ t) (event : Nat → Bool) (j : Nat)
    (ht : hits t event j = true) : hits s event j = true := by
  simp only [hits, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  exact ⟨ht.1, Nat.dvd_trans h ht.2⟩

theorem dyadic_hits_nested {k l : Nat} (h : k ≤ l) (event : Nat → Bool) (j : Nat)
    (ht : hits (2^l) event j = true) : hits (2^k) event j = true :=
  hits_nested (Nat.pow_dvd_pow 2 h) event j ht

def Nondecreasing (p : Nat → Nat) : Prop :=
  ∀ ⦃i j⦄, i ≤ j → p i ≤ p j

theorem prefixCount_mono (e : Nat → Bool) : Nondecreasing (prefixCount e) := by
  intro i j h
  induction j with
  | zero =>
    have : i = 0 := by omega
    rw [this]; exact Nat.le_refl _
  | succ j ih =>
    by_cases hj : i = j+1
    · rw [hj]; exact Nat.le_refl _
    have := ih (by omega)
    rw [prefixCount]
    omega

/-- Number of hits in (i,j], capped at Q. Here p is the hit prefix. -/
def count (Q : Nat) (p : Nat → Nat) (i j : Nat) : Nat :=
  min Q (p j - p i)

theorem count_hits (Q stride : Nat) (e : Nat → Bool) (i j : Nat) :
    count Q (prefixCount (hits stride e)) i j =
      min Q (prefixCount e j / stride - prefixCount e i / stride) := by
  simp only [count, prefix_hits]

/-- Rounding the two ends of an interval introduces a strict error of less
than one stride, including after both totals have been capped. -/
theorem stride_error {s : Nat} (hs : 0 < s) (Q x y : Nat) :
    let a := s * min Q (y / s - x / s)
    let b := min (s * Q) (y - x)
    a < b + s ∧ b < a + s := by
  have hx := Nat.div_add_mod x s
  have hy := Nat.div_add_mod y s
  have hmx := Nat.mod_lt x hs
  have hmy := Nat.mod_lt y hs
  have mulmin (u v : Nat) : s * min u v = min (s*u) (s*v) := by
    rcases Nat.le_total u v with h | h
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_left s h)]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_left s h)]
  dsimp only
  rw [mulmin, Nat.mul_sub]
  omega

variable {Q : Nat} {p x : Nat → Nat}

def mismatch (x y : Nat) := if x = y then 0 else 1

@[simp] theorem mismatch_zero (x y : Nat) : mismatch x y = 0 ↔ x = y := by
  simp [mismatch]

/-- Local update at the step immediately after cut j. -/
def step (Q : Nat) (p x : Nat → Nat) (j : Nat) : Nat :=
  min Q (x j + (p (j+1) - p j))

/-- Initial test and one update test per subsequent step. -/
def failures (Q : Nat) (p x : Nat → Nat) : Nat → Nat
  | 0 => mismatch (x 0) 0
  | j+1 => failures Q p x j + mismatch (x (j+1)) (step Q p x j)

theorem failures_zero_iff (Q : Nat) (p x : Nat → Nat) (n : Nat) :
    failures Q p x n = 0 ↔ x 0 = 0 ∧ ∀ j < n, x (j+1) = step Q p x j := by
  induction n with
  | zero => simp [failures]
  | succ n ih =>
    rw [failures, Nat.add_eq_zero_iff, ih, mismatch_zero]
    constructor
    · rintro ⟨⟨hx, h⟩, hn⟩
      refine ⟨hx, fun j hj => ?_⟩
      by_cases he : j = n
      · exact he ▸ hn
      · exact h j (by omega)
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, fun j hj => h j (by omega)⟩, h n (by omega)⟩

theorem step_count (Q : Nat) (hp : Nondecreasing p) (j : Nat) :
    count Q p 0 (j+1) = step Q p (count Q p 0) j := by
  have h := hp (Nat.zero_le j)
  have h' : p j ≤ p (j+1) := hp (Nat.le_succ j)
  unfold step count
  omega

theorem failures_zero_iff_count (Q : Nat) (hp : Nondecreasing p) (x : Nat → Nat)
    (n : Nat) :
    failures Q p x n = 0 ↔ ∀ j ≤ n, x j = count Q p 0 j := by
  rw [failures_zero_iff]
  constructor
  · rintro ⟨hx, h⟩ j hj
    induction j with
    | zero => simp [hx, count]
    | succ j ih =>
      rw [h j hj, step_count Q hp]
      unfold step
      rw [ih (by omega)]
  · intro h
    refine ⟨by simpa [count] using h 0 (by omega), fun j hj => ?_⟩
    rw [h (j+1) hj, step_count Q hp]
    unfold step
    rw [h j (by omega)]

/-- The suffix after cut a in the original reading order. -/
def forward (a : Nat) (x : Nat → Nat) (t : Nat) := x (a+t)

/-- Snapshots at cuts b, b-1, ... for the right count. -/
def backward (b : Nat) (x : Nat → Nat) (t : Nat) := x (b-t)

/-- Reflect the very same hits. Recomputing strides after reversing the
event sequence could choose different hits. -/
def reflected (b : Nat) (p : Nat → Nat) (t : Nat) := p b - p (b-t)

theorem forward_mono (a : Nat) (hp : Nondecreasing p) : Nondecreasing (forward a p) :=
  fun _ _ h => hp (Nat.add_le_add_left h a)

theorem reflected_mono (b : Nat) (hp : Nondecreasing p) :
    Nondecreasing (reflected b p) :=
  fun _ _ h => Nat.sub_le_sub_left (hp (Nat.sub_le_sub_left h b)) (p b)

theorem reflected_step (hp : Nondecreasing p) (b t : Nat) :
    reflected b p (t+1) - reflected b p t = p (b-t) - p (b-(t+1)) := by
  have h : p (b-t) ≤ p b := hp (Nat.sub_le b t)
  have h' : p (b-(t+1)) ≤ p (b-t) := hp (by omega)
  unfold reflected
  omega

/-- Failures on (a,b], counting both initializations and both sets of updates. -/
def rowFailures (Q : Nat) (p A B : Nat → Nat) (a b : Nat) : Nat :=
  failures Q (forward a p) (forward a A) (b-a) +
  failures Q (reflected b p) (backward b B) (b-a)

theorem rowFailures_zero_iff_tests (Q : Nat) (hp : Nondecreasing p)
    (A B : Nat → Nat) (a b : Nat) :
    rowFailures Q p A B a b = 0 ↔
      A a = 0 ∧ B b = 0 ∧ ∀ j, a ≤ j → j < b →
        A (j+1) = min Q (A j + (p (j+1) - p j)) ∧
        B j = min Q (B (j+1) + (p (j+1) - p j)) := by
  rw [rowFailures, Nat.add_eq_zero_iff, failures_zero_iff, failures_zero_iff]
  simp only [step, reflected_step hp, forward, backward, Nat.add_zero, Nat.sub_zero]
  constructor
  · rintro ⟨⟨ha, hA⟩, hb, hB⟩
    refine ⟨ha, hb, fun j haj hjb => ?_⟩
    have hl := hA (j-a) (by omega)
    have hr := hB (b-(j+1)) (by omega)
    rw [show a+(j-a+1) = j+1 by omega, show a+(j-a) = j by omega] at hl
    rw [show b-(b-(j+1)+1) = j by omega, show b-(b-(j+1)) = j+1 by omega] at hr
    exact ⟨hl, hr⟩
  · rintro ⟨ha, hb, h⟩
    refine ⟨⟨ha, fun t ht => ?_⟩, hb, fun t ht => ?_⟩
    · exact (h (a+t) (by omega) (by omega)).1
    · have hr := (h (b-(t+1)) (by omega) (by omega)).2
      rw [show b-(t+1)+1 = b-t by omega] at hr
      exact hr

theorem rowFailures_zero_iff_exact (Q : Nat) (hp : Nondecreasing p)
    (A B : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    rowFailures Q p A B a b = 0 ↔
      ∀ j, a ≤ j → j ≤ b → A j = count Q p a j ∧ B j = count Q p j b := by
  rw [rowFailures, Nat.add_eq_zero_iff, failures_zero_iff_count Q (forward_mono a hp),
    failures_zero_iff_count Q (reflected_mono b hp)]
  simp only [count, forward, backward, reflected, Nat.add_zero, Nat.sub_zero,
    Nat.sub_self]
  constructor
  · rintro ⟨hA, hB⟩ j haj hjb
    have hl := hA (j-a) (by omega)
    have hr := hB (b-j) (by omega)
    rw [show a+(j-a) = j by omega] at hl
    rw [show b-(b-j) = j by omega] at hr
    exact ⟨hl, hr⟩
  · intro h
    exact ⟨fun t ht => (h (a+t) (by omega) (by omega)).1,
           fun t ht => (h (b-t) (by omega) (by omega)).2⟩

theorem exact_at_cut {A B : Nat → Nat} {a b j : Nat} (hp : Nondecreasing p)
    (hz : rowFailures Q p A B a b = 0) (haj : a ≤ j) (hjb : j ≤ b) :
    A j = count Q p a j ∧ B j = count Q p j b :=
  (rowFailures_zero_iff_exact Q hp A B (Nat.le_trans haj hjb)).mp hz j haj hjb

/-- Passing both update tests preserves the capped sum without any
assumption about the tests at other steps. -/
theorem same_total {a b a' b' e : Nat} (ha : a' = min Q (a+e))
    (hb : b = min Q (b'+e)) : min Q (a+b) = min Q (a'+b') := by
  omega

theorem exact_total {A B : Nat → Nat} {a b j : Nat} (hp : Nondecreasing p)
    (hz : rowFailures Q p A B a b = 0) (haj : a ≤ j) (hjb : j ≤ b) :
    min Q (A j + B j) = count Q p a b := by
  obtain ⟨ha, hb⟩ := exact_at_cut hp hz haj hjb
  rw [ha, hb]
  have hi := hp haj
  have hj := hp hjb
  unfold count
  omega

theorem zero_failure_error {A B : Nat → Nat} {a b j s : Nat} (hs : 0 < s)
    (e : Nat → Bool) (hz : rowFailures Q (prefixCount (hits s e)) A B a b = 0)
    (haj : a ≤ j) (hjb : j ≤ b) :
    let l := count (s*Q) (prefixCount e) a j
    let r := count (s*Q) (prefixCount e) j b
    s*A j < l+s ∧ l < s*A j+s ∧ s*B j < r+s ∧ r < s*B j+s := by
  obtain ⟨ha,hb⟩ := exact_at_cut (prefixCount_mono _) hz haj hjb
  dsimp only
  rw [ha, hb, count_hits, count_hits]
  obtain ⟨hl,hl'⟩ := stride_error hs Q (prefixCount e a) (prefixCount e j)
  exact ⟨hl, hl', stride_error hs Q (prefixCount e j) (prefixCount e b)⟩

/-! ## Charging failed tests to the changes in extra hits -/

/-- Count changes from a starting value of zero, including any initial change. -/
def changes (x : Nat → Nat) : Nat → Nat
  | 0 => mismatch (x 0) 0
  | i+1 => changes x i + mismatch (x (i+1)) (x i)

private theorem mismatch_le {a b c d : Nat} (h : c = d → a = b) :
    mismatch a b ≤ mismatch c d := by
  by_cases hcd : c = d
  · simp [mismatch, hcd, h hcd]
  · unfold mismatch
    split <;> simp

/-- If the excess is unchanged, the update must pass. This uses the upper
bound on the new proposed count, even if the true count is about to clip. -/
theorem step_of_equal_excess (hp : Nondecreasing p) (j r : Nat)
    (hu : x j = count Q p 0 j + r) (hv : x (j+1) = count Q p 0 (j+1) + r)
    (hcap : x (j+1) ≤ Q) :
    x (j+1) = step Q p x j := by
  rw [step_count Q hp] at hv
  unfold step at hv ⊢
  omega

theorem failures_le_changes (hp : Nondecreasing p) (extra : Nat → Nat)
    (n : Nat) (hx : ∀ i ≤ n, x i = count Q p 0 i + extra i)
    (hcap : ∀ i ≤ n, x i ≤ Q) :
    failures Q p x n ≤ changes extra n := by
  induction n with
  | zero =>
    rw [failures, changes]
    apply mismatch_le
    intro he
    simpa [he, count] using hx 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [failures, changes]
    apply Nat.add_le_add (ih (fun i hi => hx i (by omega))
      (fun i hi => hcap i (by omega)))
    apply mismatch_le
    intro he
    exact step_of_equal_excess hp n (extra n) (hx n (by omega))
      (by rw [hx (n+1) (by omega), he]) (hcap _ (Nat.le_refl _))

private theorem mismatch_add_le (a b c d : Nat) :
    mismatch (a+b) (c+d) ≤ mismatch a c + mismatch b d := by
  unfold mismatch
  repeat' split
  all_goals omega

theorem changes_add_le (x y : Nat → Nat) (n : Nat) :
    changes (fun i => x i + y i) n ≤ changes x n + changes y n := by
  induction n with
  | zero => exact mismatch_add_le _ _ 0 0
  | succ n ih =>
    simp only [changes]
    have := mismatch_add_le (x (n+1)) (y (n+1)) (x n) (y n)
    omega

/-- One incidence is present on [start,stop), in the order of the trace. -/
def present (w : Nat × Nat) (j : Nat) : Nat :=
  if w.1 ≤ j ∧ j < w.2 then 1 else 0

theorem changes_present_le (w : Nat × Nat) (n : Nat) :
    changes (present w) n ≤ 2 := by
  have aux : ∀ j, changes (present w) j ≤
      (if w.1 ≤ j then 1 else 0) + (if w.2 ≤ j then 1 else 0) := by
    intro j
    induction j with
    | zero =>
      rw [changes]
      unfold mismatch present
      repeat' split
      all_goals omega
    | succ j ih =>
      rw [changes]
      unfold mismatch
      simp only [present] at ih ⊢
      repeat' first | split | split at ih
      all_goals omega
  have := aux n
  split at this <;> split at this <;> omega

/-- Multiplicity is allowed. Different hits can be extra over the same cuts. -/
def extraCount : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | w :: ws, i => present w i + extraCount ws i

theorem changes_extraCount_le (ws : List (Nat × Nat)) (n : Nat) :
    changes (extraCount ws) n ≤ 2*ws.length := by
  induction ws with
  | nil =>
    suffices h : changes (extraCount []) n = 0 by omega
    induction n with
    | zero => rfl
    | succ j ih => rw [changes, ih]; rfl
  | cons w ws ih =>
    have h := changes_add_le (present w) (extraCount ws) n
    have hc : extraCount (w :: ws) = fun j => present w j + extraCount ws j := by
      funext j
      rfl
    rw [hc, List.length_cons]
    have := changes_present_le w n
    omega

theorem failures_le_twice (hp : Nondecreasing p) (ws : List (Nat × Nat))
    (n : Nat) (hx : ∀ i ≤ n, x i = count Q p 0 i + extraCount ws i)
    (hcap : ∀ i ≤ n, x i ≤ Q) :
    failures Q p x n ≤ 2 * ws.length :=
  Nat.le_trans (failures_le_changes hp _ n hx hcap) (changes_extraCount_le ws n)

/-- An incidence can pay for one entry and one exit in its own reading
direction. This covers failed initializations as well as internal failures. -/
theorem rowFailures_le_twice {A B : Nat → Nat} {a b : Nat} (hab : a ≤ b)
    (hp : Nondecreasing p) (left right : List (Nat × Nat))
    (hl : ∀ j, a ≤ j → j ≤ b → A j = count Q p a j + extraCount left (j-a))
    (hr : ∀ j, a ≤ j → j ≤ b → B j = count Q p j b + extraCount right (b-j))
    (hc : ∀ j, a ≤ j → j ≤ b → A j ≤ Q ∧ B j ≤ Q) :
    rowFailures Q p A B a b ≤ 2 * (left.length + right.length) := by
  rw [rowFailures, Nat.mul_add]
  apply Nat.add_le_add
  · apply failures_le_twice (forward_mono a hp)
    · intro i hi
      have h := hl (a+i) (by omega) (by omega)
      rw [show (a+i)-a=i by omega] at h
      exact h
    · exact fun i hi => (hc (a+i) (by omega) (by omega)).1
  · apply failures_le_twice (reflected_mono b hp)
    · intro i hi
      have h := hr (b-i) (by omega) (by omega)
      rw [show b-(b-i)=i by omega] at h
      simpa only [backward, count, reflected, Nat.sub_zero, Nat.sub_self] using h
    · exact fun i hi => (hc (b-i) (by omega) (by omega)).2


/-! ## From monotone rounded thresholds to incidence intervals

Old hits have ages 0,1,... at the start of the row in the direction of
reading. Only the Q most recent can still contribute. A hit of age v drops
out as soon as v plus the number of new hits reaches Q. Its rounded
threshold can be extended constantly after that point. All masses in
this section are in integer units (one can clear a common denominator).
-/

/-- First cut through n at which a nondecreasing function reaches a given
level, using n+1 as the sentinel when there is no such cut. -/
def firstGE (p : Nat → Nat) (level : Nat) : Nat → Nat
  | 0 => if level ≤ p 0 then 0 else 1
  | n+1 => if level ≤ p (n+1) then firstGE p level n else n+2

theorem firstGE_bound (p : Nat → Nat) (level n : Nat) :
    firstGE p level n ≤ n+1 := by
  induction n with
  | zero => rw [firstGE]; split <;> omega
  | succ n ih => rw [firstGE]; split <;> omega

theorem firstGE_le_iff (hp : Nondecreasing p) (level : Nat) {i n : Nat} (hi : i ≤ n) :
    firstGE p level n ≤ i ↔ level ≤ p i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    rw [this, firstGE]
    split <;> omega
  | succ n ih =>
    rw [firstGE]
    split
    · by_cases h : i ≤ n
      · exact ih h
      · have : i = n+1 := by omega
        rw [this]
        exact iff_of_true (firstGE_bound p level n) (by assumption)
    · have h : p i ≤ p (n+1) := hp hi
      omega

/-- Potential false positive at cut t for a hit of initial age v. -/
def extraHit (Q : Nat) (p : Nat → Nat) (R : Nat → Nat → Nat) (mass t v : Nat) : Bool :=
  decide (mass ≤ R v t ∧ p t < p 0 + (Q-v))

/-- The window can be empty, including when a threshold reaches the start
mass only after this hit has already expired. -/
def hitWindow (Q : Nat) (p : Nat → Nat) (R : Nat → Nat → Nat) (mass n v : Nat) :
    Nat × Nat :=
  (firstGE (R v) mass n, firstGE p (p 0 + (Q-v)) n)

theorem extraHit_iff (hp : Nondecreasing p) {R : Nat → Nat → Nat}
    (hR : ∀ v, Nondecreasing (R v)) (mass v : Nat) {i n : Nat} (hi : i ≤ n) :
    extraHit Q p R mass i v = true ↔
      (hitWindow Q p R mass n v).1 ≤ i ∧ i < (hitWindow Q p R mass n v).2 := by
  simp only [extraHit, decide_eq_true_eq, hitWindow, firstGE_le_iff (hR v) mass hi]
  have h := firstGE_le_iff hp (p 0 + (Q-v)) hi
  omega

/-- The list of old hits that are ever erroneously included in this row. -/
def incidences (Q : Nat) (p : Nat → Nat) (R : Nat → Nat → Nat) (mass n : Nat) :
    List Nat :=
  let w := hitWindow Q p R mass n
  (List.range Q).filter (fun v => decide ((w v).1 < (w v).2))

theorem mem_incidences (hp : Nondecreasing p) {R : Nat → Nat → Nat}
    (hR : ∀ v, Nondecreasing (R v)) (mass n v : Nat) :
    v ∈ incidences Q p R mass n ↔ v < Q ∧ ∃ i ≤ n, extraHit Q p R mass i v = true := by
  simp only [incidences, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hlt⟩
    have hu : (hitWindow Q p R mass n v).2 ≤ n+1 := firstGE_bound p _ n
    have hi : (hitWindow Q p R mass n v).1 ≤ n := by omega
    exact ⟨hv, _, hi, (extraHit_iff hp hR mass v hi).mpr ⟨Nat.le_refl _, hlt⟩⟩
  · rintro ⟨hv, i, hi, h⟩
    have := (extraHit_iff hp hR mass v hi).mp h
    exact ⟨hv, by omega⟩

private theorem extra_windows (hp : Nondecreasing p) {R : Nat → Nat → Nat}
    (hR : ∀ v, Nondecreasing (R v)) (mass : Nat) {i n : Nat} (hi : i ≤ n)
    (vs : List Nat) :
    let w := hitWindow Q p R mass n
    (vs.filter (extraHit Q p R mass i)).length =
      extraCount ((vs.filter (fun v => decide ((w v).1 < (w v).2))).map w) i := by
  dsimp only
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    let w := hitWindow Q p R mass n
    have ht : extraHit Q p R mass i v = true ↔ (w v).1 ≤ i ∧ i < (w v).2 :=
      extraHit_iff hp hR mass v hi
    simp only [List.filter_cons, List.filter_cons, decide_eq_true_eq, ht]
    by_cases h : (w v).1 < (w v).2
    · rw [if_pos h, List.map_cons, extraCount, present]
      split
      · rw [List.length_cons, ih, Nat.add_comm]
      · simpa only [Nat.zero_add] using ih
    · rw [if_neg h, if_neg (by omega)]
      exact ih

private theorem length_filter_lt (P : Nat → Bool) (bound n : Nat)
    (h : ∀ i, P i = true → i < bound) :
    ((List.range n).filter P).length ≤ bound := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : P n = true
    · have ht := List.length_filter_le P (List.range (n+1))
      rw [List.length_range] at ht
      exact Nat.le_trans ht (h n hn)
    · simpa only [List.range_succ, List.filter_append, List.filter_cons_of_neg hn,
        List.filter_nil, List.append_nil] using ih

/-- On a rounded witness all true hits are included and the remaining
contributions are precisely the incorrectly included old hits. -/
def rounded (Q : Nat) (p : Nat → Nat) (R : Nat → Nat → Nat) (mass i : Nat) : Nat :=
  count Q p 0 i + ((List.range Q).filter (extraHit Q p R mass i)).length

theorem rounded_le (Q : Nat) (hp : Nondecreasing p) (R : Nat → Nat → Nat) (mass i : Nat) :
    rounded Q p R mass i ≤ Q := by
  have he : ∀ v, extraHit Q p R mass i v = true → v < Q - (p i - p 0) := by
    intro v hv
    simp only [extraHit, decide_eq_true_eq] at hv
    have := hp (Nat.zero_le i)
    omega
  have := length_filter_lt _ _ Q he
  unfold rounded count
  omega

theorem rounded_failures_le (Q : Nat) (hp : Nondecreasing p) {R : Nat → Nat → Nat}
    (hR : ∀ v, Nondecreasing (R v)) (mass n : Nat) :
    failures Q p (rounded Q p R mass) n ≤ 2 * (incidences Q p R mass n).length := by
  let ws := (incidences Q p R mass n).map (hitWindow Q p R mass n)
  have he : ∀ i ≤ n, rounded Q p R mass i = count Q p 0 i + extraCount ws i := by
    intro i hi
    exact congrArg (count Q p 0 i + ·) (extra_windows hp hR mass hi (List.range Q))
  have h := failures_le_twice hp ws n he (fun i _ => rounded_le _ hp _ _ _)
  simpa only [ws, List.length_map] using h


/-! ## Integer arithmetic for the rounded threshold

Write the precision as 1/k and work in units in which one full start
has mass k*u. At level d the grid stride is then u*2^d.
-/

def level (unit gap : Nat) := (max 1 (gap / unit)).log2

theorem level_mono (unit : Nat) {a b : Nat} (h : a ≤ b) :
    level unit a ≤ level unit b := by
  apply (Nat.le_log2 (by omega : max 1 (b/unit) ≠ 0)).mpr
  have hdiv : a/unit ≤ b/unit := Nat.div_le_div_right h
  exact Nat.le_trans (Nat.log2_self_le (by omega : max 1 (a/unit) ≠ 0)) (by omega)

theorem level_upper {unit : Nat} (hu : 0 < unit) (gap : Nat) :
    gap < 2 ^ (level unit gap + 1) * unit := by
  apply (Nat.div_lt_iff_lt_mul hu).mp
  have h : max 1 (gap/unit) < 2 ^ (level unit gap + 1) :=
    (Nat.log2_lt (by omega : max 1 (gap/unit) ≠ 0)).mp (Nat.lt_succ_self _)
  omega

theorem level_lower {unit gap : Nat} (hu : 0 < unit) (h : unit ≤ gap) :
    2 ^ level unit gap * unit ≤ gap := by
  have h1 : 1 ≤ gap/unit := (Nat.le_div_iff_mul_le hu).mpr (by simpa using h)
  apply (Nat.le_div_iff_mul_le hu).mp
  have ht := Nat.log2_self_le (by omega : max 1 (gap/unit) ≠ 0)
  exact Nat.le_trans ht (by omega)

/-- For consecutive scales with factor-two decay, d_h+h is nondecreasing. -/
theorem level_adjacent {unit a b : Nat} (hu : 0 < unit) (h : a ≤ b*2) :
    level unit a ≤ level unit b + 1 := by
  have hu' := level_upper hu b
  have hx : a < 2 ^ (level unit b + 1 + 1) * unit := by
    rw [Nat.pow_succ, Nat.mul_right_comm]
    omega
  have hd := (Nat.div_lt_iff_lt_mul hu).mpr hx
  have hp : 1 < 2 ^ (level unit b + 1 + 1) := by
    rw [Nat.pow_succ]
    have := Nat.pow_pos (n := level unit b + 1) (by omega : 0 < 2)
    omega
  exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega : max 1 (a/unit) ≠ 0)).mpr (by omega))

def roundUp (s x : Nat) := (x+s-1)/s*s

theorem roundUp_bounds {s : Nat} (hs : 0 < s) (x : Nat) :
    x ≤ roundUp s x ∧ roundUp s x < x+s := by
  have h := Nat.mod_add_div (x+s-1) s
  rw [Nat.mul_comm s] at h
  have := Nat.mod_lt (x+s-1) hs
  unfold roundUp
  omega

theorem roundUp_mono {s t : Nat} (hs : 0 < s) (ht : 0 < t) (hst : s ∣ t) (x : Nat) :
    roundUp s x ≤ roundUp t x := by
  have hd : s ∣ roundUp t x := Nat.dvd_trans hst (Nat.dvd_mul_left _ _)
  obtain ⟨m, hm⟩ := hd
  have hx := (roundUp_bounds ht x).1
  rw [hm, Nat.mul_comm s m] at hx ⊢
  exact Nat.mul_le_mul_right s ((Nat.div_le_iff_le_mul hs).mpr (by omega))

def grid (k u gap : Nat) := 2 ^ level (k*u) gap * u

theorem grid_pos (k : Nat) {u : Nat} (hu : 0 < u) (gap : Nat) :
    0 < grid k u gap :=
  Nat.mul_pos (Nat.pow_pos (by decide)) hu

theorem grid_error {k u gap : Nat} (hk : 0 < k) (hu : 0 < u)
    (h : k*u ≤ gap) (x : Nat) :
    (roundUp (grid k u gap) x - x) * k ≤ gap := by
  have he := (roundUp_bounds (grid_pos k hu gap) x).2
  have hg : grid k u gap * k ≤ gap := by
    unfold grid
    rw [Nat.mul_right_comm, Nat.mul_assoc]
    exact level_lower (Nat.mul_pos hk hu) h
  exact Nat.le_trans (Nat.mul_le_mul_right k (by omega : roundUp (grid k u gap) x - x ≤
    grid k u gap)) hg

theorem grid_threshold_mono (k : Nat) {u : Nat} (hu : 0 < u)
    {g : Nat → Nat} (hg : Nondecreasing g) (x : Nat) :
    Nondecreasing (fun t => roundUp (grid k u (g t)) x) := by
  intro i j h
  exact roundUp_mono (grid_pos k hu _) (grid_pos k hu _)
    (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (level_mono _ (hg h))) u) x


/-- The nonnegative symbol is the offset from floor(total/stride)+1.
The extra unit also represents a rounded threshold just above total. -/
def offset (s x total : Nat) := total/s + 1 - roundUp s x / s

theorem offset_decode {s x total : Nat} (hs : 0 < s) (h : x ≤ total) :
    (total/s + 1 - offset s x total) * s = roundUp s x := by
  have hdiv : roundUp s x / s ≤ total/s + 1 := by
    rw [← Nat.add_div_right total hs]
    exact Nat.div_le_div_right (by have := (roundUp_bounds hs x).2; omega)
  rw [offset, Nat.sub_sub_self hdiv, roundUp, Nat.mul_div_cancel _ hs]

theorem offset_bound {k u x total : Nat} (hk : 0 < k) (hu : 0 < u) (h : x ≤ total) :
    offset (grid k u (total-x)) x total ≤ 2*k + 1 := by
  let s := grid k u (total-x)
  have hs : 0 < s := grid_pos _ hu _
  have gap : total - x < (2*k)*s := by
    have hu' := level_upper (Nat.mul_pos hk hu) (total-x)
    rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_assoc 2 k u, ← Nat.mul_assoc,
      Nat.mul_comm _ (2*k), Nat.mul_assoc] at hu'
    exact hu'
  have he : x ≤ roundUp s x := (roundUp_bounds hs x).1
  have ht := Nat.mod_add_div (roundUp s x) s
  rw [Nat.mul_comm s] at ht
  have hm := Nat.mod_lt (roundUp s x) hs
  have hb : total/s ≤ roundUp s x / s + 2*k := by
    apply (Nat.div_le_iff_le_mul hs).mpr
    rw [Nat.add_mul]
    omega
  change total/s + 1 - roundUp s x / s ≤ 2*k + 1
  omega

end IntervalSums.CutCounters
