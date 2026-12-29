/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCounters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Grouping consecutive events in one transition

The map g sends an original cut to its cut in the expanded event sequence.
When all updates in a group pass, their single capped update also passes.
Consequently grouping does not increase the number of failed tests, even
if the proposed counters are inaccurate elsewhere. Both endpoint tests
are retained. Empty groups are permitted for counters within their caps.
-/
namespace IntervalSums.CutGroups
open CutCounters

variable {Q : Nat} {p x g : Nat → Nat}

theorem failures_mono (Q : Nat) (p x : Nat → Nat) :
    Nondecreasing (failures Q p x) := by
  intro i j hij
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j+1
    · rw [h]
      exact Nat.le_refl _
    · rw [failures]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

/-- A positive-length block with no additional failure propagates its
starting value by adding the whole prefix difference and capping once.
The starting value itself need not have passed any earlier test. -/
theorem jump_of_pass (hp : Nondecreasing p) {i j : Nat} (hij : i < j)
    (h : failures Q p x i = failures Q p x j) :
    x j = min Q (x i + (p j - p i)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hij' : i ≤ j := by omega
    have hm := failures_mono Q p x hij'
    rw [failures] at h
    have hg : mismatch (x (j+1)) (step Q p x j) = 0 := by omega
    rw [(mismatch_zero _ _).mp hg, step]
    by_cases he : i = j
    · rw [he]
    rw [ih (by omega) (by omega)]
    have hi := hp hij'
    have hj : p j ≤ p (j+1) := hp (Nat.le_succ j)
    omega

/-- Charge a failed grouped update to a failure strictly after its first
cut and no later than its last. The zero-length case needs the cap. -/
theorem jump_le (hp : Nondecreasing p) {i j : Nat} (hij : i ≤ j)
    (hcap : i = j → x i ≤ Q) :
    failures Q p x i + mismatch (x j) (min Q (x i + (p j - p i))) ≤
      failures Q p x j := by
  have hm := failures_mono Q p x hij
  by_cases he : failures Q p x i = failures Q p x j
  · have hs : x j = min Q (x i + (p j - p i)) := by
      by_cases h : i = j
      · have hb := hcap h
        subst j
        simp [Nat.min_eq_right hb]
      exact jump_of_pass hp (by omega) he
    rw [(mismatch_zero _ _).mpr hs, Nat.add_zero]
    exact hm
  · unfold mismatch
    split <;> omega

/-- Restrict a single trace to the cuts g(0),...,g(n), preserving the
initialization and testing the actual multiplicity of each whole block. -/
theorem failures_subsequence (hp : Nondecreasing p) {n : Nat}
    (h0 : g 0 = 0) (hg : ∀ j < n, g j ≤ g (j+1))
    (hcap : ∀ j < n, g j = g (j+1) → x (g j) ≤ Q) :
    failures Q (p ∘ g) (x ∘ g) n ≤ failures Q p x (g n) := by
  induction n with
  | zero => simp [h0, failures]
  | succ n ih =>
    have hi := ih (fun j hj => hg j (by omega)) (fun j hj => hcap j (by omega))
    rw [failures]
    exact Nat.le_trans (Nat.add_le_add_right hi _)
      (jump_le hp (hg n (Nat.lt_succ_self _)) (hcap n (Nat.lt_succ_self _)))

variable {A B : Nat → Nat} {a b : Nat}

/-- The forward count at the original left endpoint is tested exactly
once, at the same cut as the corresponding expanded initialization. -/
theorem forward_failures (hp : Nondecreasing p) (hg : Nondecreasing g) (hab : a ≤ b)
    (hcap : ∀ j, a ≤ j → j < b → g j = g (j+1) → A (g j) ≤ Q) :
    failures Q (forward a (p ∘ g)) (forward a (A ∘ g)) (b-a) ≤
      failures Q (forward (g a) p) (forward (g a) A) (g b - g a) := by
  let f := fun t => g (a+t) - g a
  have at_cut (t : Nat) : g a + f t = g (a+t) :=
    Nat.add_sub_of_le (hg (Nat.le_add_right ..))
  have eq (z : Nat → Nat) : forward a (z ∘ g) = forward (g a) z ∘ f := by
    funext t
    simp only [forward, Function.comp_apply, at_cut]
  have order (j : Nat) (_ : j < b-a) : f j ≤ f (j+1) :=
    Nat.sub_le_sub_right (hg (by omega : a + j ≤ a + (j+1))) _
  have cap (j : Nat) (hj : j < b-a) (he : f j = f (j+1)) :
      forward (g a) A (f j) ≤ Q := by
    rw [forward, at_cut]
    apply hcap (a+j) (by omega) (by omega)
    rw [← at_cut j, he, at_cut, Nat.add_assoc]
  have h := failures_subsequence (forward_mono (g a) hp)
    (show f 0 = 0 by simp [f]) order cap
  rw [show f (b-a) = g b - g a by simp [f, Nat.add_sub_of_le hab]] at h
  rw [eq p, eq A]
  exact h

/-- In reverse order the map of cuts must be reflected as well. This
retains the terminal test at g(b) and uses the same event sequence. -/
theorem backward_failures (hp : Nondecreasing p) (hg : Nondecreasing g) (hab : a ≤ b)
    (hcap : ∀ j, a ≤ j → j < b → g j = g (j+1) → B (g j) ≤ Q) :
    failures Q (reflected b (p ∘ g)) (backward b (B ∘ g)) (b-a) ≤
      failures Q (reflected (g b) p) (backward (g b) B) (g b - g a) := by
  let f := fun t => g b - g (b-t)
  have at_cut (t : Nat) : g b - f t = g (b-t) :=
    Nat.sub_sub_self (hg (Nat.sub_le b t))
  have eqp : reflected b (p ∘ g) = reflected (g b) p ∘ f := by
    funext t
    simp only [reflected, Function.comp_apply, at_cut]
  have eqB : backward b (B ∘ g) = backward (g b) B ∘ f := by
    funext t
    simp only [backward, Function.comp_apply, at_cut]
  have order (j : Nat) (_ : j < b-a) : f j ≤ f (j+1) :=
    Nat.sub_le_sub_left (hg (by omega : b - (j+1) ≤ b-j)) _
  have cap (j : Nat) (hj : j < b-a) (he : f j = f (j+1)) :
      backward (g b) B (f j) ≤ Q := by
    rw [backward, he, at_cut]
    apply hcap (b-(j+1)) (by omega) (by omega)
    rw [show b-(j+1)+1 = b-j by omega, ← at_cut j, he, at_cut]
  have h := failures_subsequence (reflected_mono (g b) hp)
    (show f 0 = 0 by simp [f]) order cap
  rw [show f (b-a) = g b - g a by simp [f, Nat.sub_sub_self hab]] at h
  rw [eqp, eqB]
  exact h


/-- For nondecreasing groups, it suffices to check the cap at retained
cuts. Thus repeated cuts are allowed, including at the endpoints. -/
theorem rowFailures_subsequence (hp : Nondecreasing p) (hg : Nondecreasing g)
    (hab : a ≤ b) (hcap : ∀ j, a ≤ j → j ≤ b → A (g j) ≤ Q ∧ B (g j) ≤ Q) :
    rowFailures Q (p ∘ g) (A ∘ g) (B ∘ g) a b ≤
      rowFailures Q p A B (g a) (g b) :=
  Nat.add_le_add
    (forward_failures hp hg hab (fun j ha hb _ => (hcap j ha (Nat.le_of_lt hb)).1))
    (backward_failures hp hg hab (fun j ha hb _ => (hcap j ha (Nat.le_of_lt hb)).2))

/-- The expansion in the paper reserves at least one slot per layer.
For this case the inequality holds even on arbitrary proposed values. -/
theorem rowFailures_strict (hp : Nondecreasing p) (hg : Nondecreasing g)
    (hab : a ≤ b) (hs : ∀ j, a ≤ j → j < b → g j < g (j+1)) :
    rowFailures Q (p ∘ g) (A ∘ g) (B ∘ g) a b ≤
      rowFailures Q p A B (g a) (g b) :=
  Nat.add_le_add
    (forward_failures hp hg hab (fun j ha hb h => False.elim ((Nat.ne_of_lt (hs j ha hb)) h)))
    (backward_failures hp hg hab (fun j ha hb h => False.elim ((Nat.ne_of_lt (hs j ha hb)) h)))

/-- Retaining the endpoints of the expanded row suffices. The map of
cuts need not start at zero on the full sequence. -/
theorem rowFailures_endpoints (hp : Nondecreasing p) (hg : Nondecreasing g)
    (hab : a ≤ b) (hcap : ∀ j, a ≤ j → j ≤ b → A (g j) ≤ Q ∧ B (g j) ≤ Q)
    {l r : Nat} (hl : g a = l) (hr : g b = r) :
    rowFailures Q (p ∘ g) (A ∘ g) (B ∘ g) a b ≤ rowFailures Q p A B l r := by
  rw [← hl, ← hr]
  exact rowFailures_subsequence hp hg hab hcap


/-! ## Expanding nested multiplicities into unit events -/

/-- The j-th group consists of positions g(j)+1 through g(j+1).
Use the first m(j) positions as events. The argument n counts groups. -/
def slots (g m : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, k => if k ≤ g n then slots g m n k else
      decide (k ≤ g (n+1) ∧ k ≤ g n + m n)

variable {m : Nat → Nat} {n j : Nat}

/-- The event sets are nested across levels at every expanded slot. -/
theorem slots_nested {m' : Nat → Nat} (g : Nat → Nat)
    (h : ∀ i < n, m' i ≤ m i) (k : Nat) :
    slots g m' n k = true → slots g m n k = true := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    rw [slots, slots]
    split
    · exact ih (fun i hi => h i (by omega))
    · simp only [decide_eq_true_eq]
      have := h n (Nat.lt_succ_self n)
      omega

theorem slots_in_group (hg : Nondecreasing g) (hj : j < n) (m : Nat → Nat)
    {k : Nat} (hk : g j < k) (hk' : k ≤ g (j+1)) :
    slots g m n k = decide (k ≤ g j + m j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [slots]
    by_cases h : j = n
    · subst n
      simp [Nat.not_le_of_lt hk, hk']
    · rw [if_pos (Nat.le_trans hk' (hg (by omega : j+1 ≤ n)))]
      exact ih (by omega)

theorem prefix_group (hg : Nondecreasing g) (hj : j < n) (m : Nat → Nat)
    {t : Nat} (ht : g j + t ≤ g (j+1)) :
    prefixCount (slots g m n) (g j + t) =
      prefixCount (slots g m n) (g j) + min t (m j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, prefixCount, ih (by omega)]
    rw [slots_in_group hg hj m (by omega) (by omega)]
    by_cases h : g j + t + 1 ≤ g j + m j
    · simp only [decide_eq_true h, Bool.toNat_true]
      omega
    · simp only [decide_eq_false h, Bool.toNat_false]
      omega

/-- At each original cut the new step count equals its prescribed
multiplicity. A capacity bound is needed only for that particular step. -/
theorem grouped_multiplicity (hg : Nondecreasing g) (hj : j < n)
    (hsize : m j ≤ g (j+1) - g j) :
    prefixCount (slots g m n) (g (j+1)) - prefixCount (slots g m n) (g j) = m j := by
  have h : g j ≤ g (j+1) := hg (Nat.le_succ j)
  have he := prefix_group hg hj m
    (show g j + (g (j+1) - g j) ≤ g (j+1) by omega)
  rw [Nat.add_sub_of_le h, Nat.min_eq_right hsize] at he
  omega

/-- Simultaneous compression of any two witnesses. For nested levels use
the same g for all multiplicities and apply slots_nested. -/
theorem grouped_row (hg : Nondecreasing g) (hsize : ∀ j < n, m j ≤ g (j+1) - g j)
    (hab : a ≤ b) (hbn : b ≤ n)
    (hcap : ∀ j, a ≤ j → j ≤ b → A (g j) ≤ Q ∧ B (g j) ≤ Q) :
    let p := prefixCount (slots g m n)
    (∀ j, a ≤ j → j < b → p (g (j+1)) - p (g j) = m j) ∧
    rowFailures Q (p ∘ g) (A ∘ g) (B ∘ g) a b ≤
      rowFailures Q p A B (g a) (g b) := by
  refine ⟨?_, rowFailures_subsequence (prefixCount_mono _) hg hab hcap⟩
  intro j _ hj
  exact grouped_multiplicity hg (by omega) (hsize j (by omega))


/-! ## Recovering prescribed prefix counts on the original layers -/

/-- The multiplicity at a coarse stride is at most that at a dividing
finer stride, also for an arc carrying many units of contribution. -/
theorem stride_nested {s t : Nat} (h : s ∣ t) (u v : Nat) :
    v / t - u / t ≤ v / s - u / s := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases hle : v+1 ≤ u
    · have hdiv : (v+1) / t ≤ u / t := Nat.div_le_div_right hle
      omega
    have hu : u / s ≤ v / s := Nat.div_le_div_right (by omega : u ≤ v)
    rw [Nat.succ_div, Nat.succ_div (b := s)]
    by_cases ht : t ∣ v+1
    · rw [if_pos ht, if_pos (Nat.dvd_trans h ht)]
      omega
    · rw [if_neg ht]
      omega

/-- Slot counts need only accommodate the finest multiplicity. -/
theorem stride_le (s u v : Nat) : v / s - u / s ≤ v - u := by
  simpa only [Nat.div_one] using stride_nested (Nat.one_dvd s) u v

/-- All hit levels can use the same positions, even for arcs that
increase a cumulative count by more than one. -/
theorem stride_slots_nested (g r : Nat → Nat) {s t : Nat} (h : s ∣ t)
    (n k : Nat) :
    slots g (fun j => r (j+1) / t - r j / t) n k = true →
    slots g (fun j => r (j+1) / s - r j / s) n k = true :=
  slots_nested g (fun _ _ => stride_nested h _ _) k

theorem grouped_prefix (hg : Nondecreasing g) (hg0 : g 0 = 0)
    (hp : Nondecreasing p) (hp0 : p 0 = 0)
    (hsize : ∀ i < n, p (i+1) - p i ≤ g (i+1) - g i) (hj : j ≤ n) :
    prefixCount (slots g (fun i => p (i+1) - p i) n) (g j) = p j := by
  induction j with
  | zero => simp [prefixCount, hg0, hp0]
  | succ j ih =>
    have hj' : j < n := by omega
    let m i := p (i+1) - p i
    have h : g j ≤ g (j+1) := hg (Nat.le_succ j)
    have h' : p j ≤ p (j+1) := hp (Nat.le_succ j)
    have he := prefix_group hg hj' m
      (show g j + (g (j+1) - g j) ≤ g (j+1) by omega)
    rw [Nat.add_sub_of_le h, Nat.min_eq_right (hsize j hj')] at he
    unfold m at he
    rw [he, ih (by omega), Nat.add_sub_of_le h']

theorem failures_congr {q : Nat → Nat} (h : ∀ i ≤ n, p i = q i) :
    failures Q p x n = failures Q q x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [failures, failures, ih (fun i hi => h i (by omega)), step, step,
      h n (Nat.le_succ n), h (n+1) (Nat.le_refl _)]

theorem rowFailures_congr {q : Nat → Nat} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → p i = q i) :
    rowFailures Q p A B a b = rowFailures Q q A B a b := by
  unfold rowFailures
  congr 1
  · apply failures_congr
    intro i hi
    exact h (a+i) (by omega) (by omega)
  · apply failures_congr
    intro i hi
    rw [reflected, reflected, h b hab (Nat.le_refl _), h (b-i) (by omega) (by omega)]

/-- Direct interface for the vector construction. On a step of
multiplicity r(j+1)-r(j), mark as many first slots as the given stride
requires. Removing the intermediate layers preserves the original
floor prefix and can only reduce the total number of failed tests. -/
theorem stride_rowFailures (hg : Nondecreasing g) (hg0 : g 0 = 0)
    {r : Nat → Nat} (hr : Nondecreasing r) (hr0 : r 0 = 0)
    (hsize : ∀ j < n, r (j+1) - r j ≤ g (j+1) - g j) (s : Nat)
    (hab : a ≤ b) (hbn : b ≤ n)
    (hcap : ∀ j, a ≤ j → j ≤ b → A (g j) ≤ Q ∧ B (g j) ≤ Q) :
    rowFailures Q (fun j => r j / s) (A ∘ g) (B ∘ g) a b ≤
      rowFailures Q (prefixCount (slots g (fun j => r (j+1) / s - r j / s) n))
        A B (g a) (g b) := by
  let c := fun j => r j / s
  have hc : Nondecreasing c := fun _ _ h => Nat.div_le_div_right (hr h)
  have hc0 : c 0 = 0 := by simp [c, hr0]
  have hsc : ∀ j < n, c (j+1) - c j ≤ g (j+1) - g j :=
    fun j hj => Nat.le_trans (stride_le s (r j) (r (j+1))) (hsize j hj)
  let e := slots g (fun i => c (i+1) - c i) n
  have he (j) (_ : a ≤ j) (hj : j ≤ b) : c j = (prefixCount e ∘ g) j :=
    (grouped_prefix hg hg0 hc hc0 hsc (Nat.le_trans hj hbn)).symm
  exact Nat.le_trans (Nat.le_of_eq (rowFailures_congr hab he))
    (rowFailures_subsequence (prefixCount_mono e) hg hab hcap)

end IntervalSums.CutGroups
