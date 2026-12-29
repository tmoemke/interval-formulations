/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutStreams
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Corollary 8. Local tests and changes of decision

The total charge splits into two endpoint tests and the costs of individual
links. Only the latter costs are needed to bound changes. We impose no
hypothesis on how the proposed counters were obtained.
-/

namespace IntervalSums.CutStable
open CutCounters Finset

variable {Q a b j : ℕ} {P A B : ℕ → ℕ} {σ D J : Type}

/-- An update in each direction across one link. -/
def link (Q e x y x' y' : ℕ) :=
  mismatch x' (min Q (x+e)) + mismatch y (min Q (y'+e))

def cost (Q : ℕ) (P A B : ℕ → ℕ) (j : ℕ) :=
  link Q (P (j+1) - P j) (A j) (B j) (A (j+1)) (B (j+1))

theorem failures_eq (Q : ℕ) (P X : ℕ → ℕ) (n : ℕ) :
    failures Q P X n = mismatch (X 0) 0 +
      ∑ j ∈ range n, mismatch (X (j+1)) (step Q P X j) := by
  induction n with
  | zero => simp [failures]
  | succ n ih => rw [failures, ih, sum_range_succ, Nat.add_assoc]

/-- Every test appears exactly once, including at the two boundary cuts. -/
theorem rowFailures_eq (hp : Nondecreasing P) (Q : ℕ) (A B : ℕ → ℕ) (a b : ℕ) :
    rowFailures Q P A B a b = mismatch (A a) 0 + mismatch (B b) 0 +
      ∑ t ∈ range (b-a), cost Q P A B (a+t) := by
  rw [rowFailures, failures_eq, failures_eq,
      ← sum_range_reflect (fun j => mismatch (backward b B (j+1))
        (step Q (reflected b P) (backward b B) j)) (b-a)]
  simp only [forward, backward, step, reflected_step hp, Nat.add_zero, Nat.sub_zero]
  rw [add_add_add_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have h := mem_range.mp ht
  rw [show b - (b-a-1-t+1) = a+t by omega, show b - (b-a-1-t) = a+t+1 by omega,
    ← Nat.add_assoc]
  rfl

/-- Only indices in the open-closed interval are observable. The endpoints
are signed so the report is defined on inconsistent proposals as well. -/
abbrev Report (σ : Type) := ℕ × Option (ℤ × ℤ × (ℤ → Option σ))

def report (Q P A B : ℕ) (sym : ℤ → σ) : Report σ :=
  let T := min Q (A+B)
  let u := (P : ℤ) - A
  let v := (P : ℤ) + B
  (T, if T < Q then some (u, v, fun x => if u < x ∧ x ≤ v then some (sym x) else none)
      else none)

def Exposes (Q P A B : ℕ) (x : ℤ) : Prop :=
  min Q (A+B) < Q ∧ (P : ℤ) - A < x ∧ x ≤ (P : ℤ) + B

theorem window {x : ℤ} {p u v K : ℕ} (h : Exposes Q p u v x) (hQ : Q ≤ K) :
    (p : ℤ) - K < x ∧ x ≤ (p : ℤ) + K := by
  unfold Exposes at h
  omega

theorem passing {p p' x y x' y' : ℕ} {s s' : ℤ → σ} (hp : p ≤ p')
    (hz : link Q (p'-p) x y x' y' = 0)
    (hs : ∀ i, Exposes Q p x y i → Exposes Q p' x' y' i → s i = s' i) :
    report Q p x y s = report Q p' x' y' s' := by
  simp only [link, Nat.add_eq_zero_iff, mismatch_zero] at hz
  have ht := same_total hz.1 hz.2
  simp only [report, ht]
  by_cases h : min Q (x'+y') < Q
  · have hu : (p : ℤ) - x = (p' : ℤ) - x' := by omega
    have hv : (p : ℤ) + y = (p' : ℤ) + y' := by omega
    simp only [if_pos h, hu, hv, Prod.mk.injEq, Option.some.injEq, true_and]
    funext i
    split
    · exact congrArg some (hs i (by unfold Exposes; omega) (by unfold Exposes; omega))
    · rfl
  · simp only [if_neg h]

/-- The number of changes on cuts a through b. -/
def switches [DecidableEq D] (d : ℕ → D) (a b : ℕ) :=
  ∑ t ∈ range (b-a), if d (a+t) = d (a+t+1) then 0 else 1

/-- A symbol only has to persist when it is reported on both sides. -/
def Consistent (Q : ℕ) (P A B : ℕ → ℕ) (sym : ℕ → ℤ → σ) (a b : ℕ) : Prop :=
  ∀ j, a ≤ j → j < b → ∀ x, Exposes Q (P j) (A j) (B j) x →
    Exposes Q (P (j+1)) (A (j+1)) (B (j+1)) x → sym j x = sym (j+1) x

theorem changes_le [DecidableEq D] (S : Finset J) (Q : J → ℕ)
    (P A B : J → ℕ → ℕ) (sym : J → ℕ → ℤ → σ)
    (hp : ∀ r ∈ S, Nondecreasing (P r))
    (hs : ∀ r ∈ S, Consistent (Q r) (P r) (A r) (B r) (sym r) a b)
    (f : (↥S → Report σ) → D) :
    switches (fun j => f (fun r => report (Q r) (P r j) (A r j) (B r j) (sym r j))) a b ≤
      ∑ r ∈ S, rowFailures (Q r) (P r) (A r) (B r) a b := by
  let c (t : ℕ) (r : J) := cost (Q r) (P r) (A r) (B r) (a+t)
  refine le_trans (b := ∑ t ∈ range (b-a), ∑ r ∈ S, c t r) ?_ ?_
  · refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.mp ht
    split
    · exact Nat.zero_le _
    · rename_i hne
      by_contra! h
      have hz : ∑ r ∈ S, c t r = 0 := by omega
      apply hne
      apply congrArg f
      funext r
      have hr : c t r = 0 := (sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ S) => Nat.zero_le (c t i))).mp hz r r.property
      exact passing (hp r r.property (Nat.le_succ _)) hr
        (hs r r.property _ (by omega) (by omega))
  · rw [sum_comm]
    refine sum_le_sum fun r hr => ?_
    rw [rowFailures_eq (hp r hr)]
    exact Nat.le_add_left _ _

variable {I : Type} {h : ℕ}

open CutEntry CutReflect

/-- Decisions on the simultaneous lists. This holds even for an arbitrary
sequence of entries not satisfying the small weighted charge guarantee. -/
theorem every_history [DecidableEq D] (S : I → Finset J) (lev : J → I → ℕ)
    (cap : J → ℕ → ℕ) (a b : I → ℕ) (E : J → Events h)
    (z : ℕ → J → CutLists.Pair I) (i : I) (sym : J → ℕ → ℤ → σ)
    (hs : ∀ r ∈ S i, Consistent (cap r (lev r i)) (p ((E r).atLevel (lev r i)))
      (fun j => (z j r).1 i) (fun j => (z j r).2 i) (sym r) (a i) (b i))
    (f : (↥(S i) → Report σ) → D) :
    switches (fun j => f (fun r => report (cap r (lev r i)) (p ((E r).atLevel (lev r i)) j)
      ((z j r).1 i) ((z j r).2 i) (sym r j))) (a i) (b i) ≤
        CutStreams.errors S lev cap a b E z i :=
  changes_le (S i) (fun r => cap r (lev r i)) (fun r => p ((E r).atLevel (lev r i)))
    (fun r j => (z j r).1 i) (fun r j => (z j r).2 i) sym (fun _ _ => p_mono _) hs f

/-- Witness version for fixed labels on the streams. Each query may use its
own decision function. Only the incidences in that query are charged. -/
theorem priced_decisions [Fintype I] [DecidableEq D]
    {n bits : ℕ} {S : I → Finset J} {ω : I → ℝ} {ρ : ℝ} {lev : J → I → ℕ}
    {cap : J → ℕ → ℕ} {a b : I → ℕ} {L : ℕ → List (J → CutLists.Pair I)}
    (H : CutStreams.Guarantee n h bits S ω ρ lev cap a b L)
    (hω : ∀ i, 0 ≤ ω i) (E : J → Events h) (he : ∀ r, CutLists.Bounded n (E r))
    (sym : J → ℕ → ℤ → σ) (f : ∀ i, (↥(S i) → Report σ) → D) :
    ∃ z : ℕ → J → CutLists.Pair I, (∀ j, z j ∈ L j) ∧
      ∑ i, ω i * (switches (fun j => f i (fun r => report (cap r (lev r i))
        (p ((E r).atLevel (lev r i)) j) ((z j r).1 i) ((z j r).2 i)
        (sym r (lev r i)))) (a i) (b i) : ℝ) ≤ ρ * ∑ i, ω i * ((S i).card : ℝ) := by
  obtain ⟨z,hz,hcost⟩ := H.2.2 E he
  refine ⟨z,hz,le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (hω i)) hcost⟩
  exact every_history S lev cap a b E z i (fun r _ => sym r (lev r i))
    (fun _ _ _ _ _ _ _ _ => rfl) (f i)

end IntervalSums.CutStable
