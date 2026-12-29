/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonHash
public import IntervalSums.ComparisonWalk
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error probability of adaptive comparisons

The same key serves all three tests in one step. The union bound is
conditional on the current cell, which is determined by the previous
keys. A moment bound counts the tapes with many bad steps.
-/

namespace IntervalSums.Comparison
open Finset

abbrev Tape (p T : ℕ) := Fin T → Key p
abbrev Plan (T : ℕ) := Fin T → Cell → Outcomes

variable {p d U T h : ℕ}

def observe (y a : Number d) (key : Key p) (c : Cell) : Outcomes :=
  (test key y a c.start,test key y a c.stop,test key y a c.mid)

def actual (y a : Number d) (t : Tape p T) : Plan T :=
  fun i => observe y a (t i)

def faulty (v : ℕ) (c : Cell) (o : Outcomes) : ℕ := if o = exactTests v c then 0 else 1

theorem bad_step [Fact p.Prime] (hd : d+10 ≤ U) (hp : 4096*U < p) (y a : Number d) (c : Cell) :
    32 * (∑ key : Key p, faulty (lcp y a) c (observe y a key c)) ≤ Fintype.card (Key p) := by
  let err (e : ℕ) (key : Key p) : ℕ :=
    if test key y a e = decide (e ≤ lcp y a) then 0 else 1
  have he (key : Key p) :
      faulty (lcp y a) c (observe y a key c) ≤ err c.start key + err c.stop key + err c.mid key := by
    simp only [faulty,observe,exactTests,err,Prod.mk.injEq]
    split_ifs <;> first | omega | tauto
  have hl := sum_le_sum (s := univ) (fun key _ => he key)
  rw [sum_add_distrib,sum_add_distrib] at hl
  have hm (e) : 128 * (∑ key, err e key) ≤ Fintype.card (Key p) := test_error hd hp _ _ _
  linarith [hm c.start,hm c.stop,hm c.mid]

theorem moment_step [Fact p.Prime] (hd : d+10 ≤ U) (hp : 4096*U < p) (y a : Number d) (c : Cell) :
    (∑ key : Key p, 32 ^ faulty (lcp y a) c (observe y a key c) : ℕ) ≤
      Fintype.card (Key p) * 2 := by
  have eq (n : ℕ) (o : Outcomes) : (32:ℕ)^faulty n c o = 1 + 31 * faulty n c o := by
    unfold faulty
    split <;> decide
  simp only [eq,sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_one,← mul_sum]
  have := bad_step hd hp y a c
  omega

def walk (h : ℕ) : {T : ℕ} → Plan T → State → State
  | 0, _, s => s
  | _+1, f, s => walk h (Fin.tail f) (step h s (f 0 (current h s)))

def faults (h v : ℕ) : {T : ℕ} → Plan T → State → ℕ
  | 0, _, _ => 0
  | _+1, f, s => faulty v (current h s) (f 0 (current h s)) +
      faults h v (Fin.tail f) (step h s (f 0 (current h s)))

theorem walk_valid (f : Plan T) {s : State} (hs : Valid h s) : Valid h (walk h f s) := by
  induction T generalizing s with
  | zero => exact hs
  | succ T ih => exact ih _ (hs.step _)

theorem progress {v : ℕ} (hv : v < 2^h) (f : Plan T) (s : State) :
    potential v s + T - 2 * (faults h v f s : ℤ) ≤ potential v (walk h f s) := by
  induction T generalizing s with
  | zero => simp [faults,walk]
  | succ T ih =>
    rw [walk,faults]
    let o := f 0 (current h s)
    have hi := ih (Fin.tail f) (step h s o)
    have hstep : potential v s + 1 - 2 * (faulty v (current h s) o : ℤ) ≤
        potential v (step h s o) := by
      unfold faulty
      split
      · rw [‹o = _›,correct_step hv]; omega
      have := lower_step h v s o
      omega
    unfold o at *
    omega

theorem moment [Fact p.Prime] (hd : d+10 ≤ U) (hp : 4096*U < p) (y a : Number d)
    (h T : ℕ) (s : State) :
    (∑ t : Tape p T, 32 ^ faults h (lcp y a) (actual y a t) s : ℕ) ≤
      Fintype.card (Tape p T) * 2^T := by
  induction T generalizing s with
  | zero => simp [faults,Tape]
  | succ T ih =>
    let e : Key p × Tape p T ≃ Tape p (T+1) := Fin.consEquiv (fun _ => Key p)
    have hf (k : Key p) (t : Tape p T) :
        faults h (lcp y a) (actual y a (e (k,t))) s =
          faulty (lcp y a) (current h s) (observe y a k (current h s)) +
          faults h (lcp y a) (actual y a t) (step h s (observe y a k (current h s))) := by
      simp [faults,actual,e,Fin.tail_def]
      rfl
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, ← Fintype.card_congr e,Fintype.card_prod]
    simp only [hf,pow_add,← mul_sum]
    apply (sum_le_sum (s := univ) (fun k _ => Nat.mul_le_mul_left _ (ih
      (step h s (observe y a k (current h s)))))).trans
    rw [← sum_mul]
    exact (Nat.mul_le_mul_right _ (moment_step hd hp y a _)).trans_eq (by ring)

def finalIndex (h : ℕ) (f : Plan T) := (current h (walk h f [])).start

def outcome (h : ℕ) (y : Number d) (f : Plan T) :=
  finish d (finalIndex h f) (bit y (finalIndex h f))

theorem few_faults (y a : Number d) (hv : d < 2^h) (f : Plan (128*h))
    (hf : faults h (lcp y a) f [] ≤ 32*h) :
    outcome h y f = decide (y < a) := by
  have he := (lcp_spec y a).1.trans_lt hv
  have hl := progress he f []
  rw [potential] at hl
  have hw : finalIndex h f = lcp y a :=
    (walk_valid f (.root (h := h))).recover he (by omega)
  rw [outcome,hw,finish_correct]

def steps (U : ℕ) := 128 * Nat.clog 2 U

def compare (U : ℕ) (y a : Number d) (t : Tape p (steps U)) :=
  outcome (Nat.clog 2 U) y (actual y a t)

theorem error_count [Fact p.Prime] (hd : d+10 ≤ U) (hp : 4096*U < p) (y a : Number d) :
    (univ.filter fun t : Tape p (steps U) => compare U y a t ≠ decide (y < a)).card * U^32 ≤
      Fintype.card (Tape p (steps U)) := by
  let h := Nat.clog 2 U
  have hu : U ≤ 2^h := Nat.le_pow_clog (by decide) U
  let S := univ.filter (fun t : Tape p (steps U) => compare U y a t ≠ decide (y < a))
  have large (t : Tape p (steps U)) (ht : t ∈ S) :
      U^32 * 2^(steps U) ≤ 32 ^ faults h (lcp y a) (actual y a t) [] := by
    have hf : ¬ faults h (lcp y a) (actual y a t) [] ≤ 32*h := fun e =>
      (mem_filter.mp ht).2 (few_faults y a (h := h) (by omega) (actual y a t) e)
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 32)).trans
    rw [← pow_mul,← pow_add,show (32:ℕ) = 2^5 by decide,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    change h * 2^5 + 128*h ≤ _
    omega
  have hsum := sum_le_sum large
  rw [sum_const,smul_eq_mul,← Nat.mul_assoc] at hsum
  have he := hsum.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => Nat.zero_le _))
  exact Nat.le_of_mul_le_mul_right (he.trans (moment hd hp y a h (steps U) [])) (by positivity)

end IntervalSums.Comparison
