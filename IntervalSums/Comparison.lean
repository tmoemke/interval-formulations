/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonRequests
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparison by prefix tests

For a fixed seed the comparator sees only the oracle of the unknown
integer. The seed contains two field elements per step. The family of
all requests is independent of every threshold and seed.
-/

namespace IntervalSums.Comparison
open Finset

variable {p d U : ℕ}

def prime (U : ℕ) (hU : 0 < U) := Nat.find (prime_exists hU)

theorem prime_spec (hU : 0 < U) :
    Nat.Prime (prime U hU) ∧ 4096*U < prime U hU ∧ prime U hU ≤ 8192*U :=
  Nat.find_spec (prime_exists hU)

theorem tape_card [Fact p.Prime] (hU : 1 < U) (hp : p ≤ 8192*U) :
    Fintype.card (Tape p (steps U)) ≤ 2^(3584 * (Nat.clog 2 U)^2) := by
  let h := Nat.clog 2 U
  have hu : U ≤ 2^h := Nat.le_pow_clog (by decide) U
  have hh : 1 ≤ h := by
    by_contra! h'
    rw [show h = 0 by omega,pow_zero] at hu
    omega
  have hp' : p ≤ 2^(14*h) := by
    apply hp.trans
    have hu' := Nat.mul_le_mul_left 8192 hu
    rw [show 8192 = 2^13 by decide, ← pow_add] at hu'
    exact hu'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card]
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul hp' hp') (steps U)).trans
  rw [← pow_add,← pow_mul]
  change 2^((14*h+14*h)*(128*h)) ≤ 2^(3584*h^2)
  exact le_of_eq (congrArg (fun m : ℕ => 2^m) (by ring))

abbrev Seed (U : ℕ) (hU : 0 < U) := Tape (prime U hU) (steps U)

instance seedPrime (hU : 0 < U) : Fact (prime U hU).Prime := ⟨(prime_spec hU).1⟩

def less {hU : 0 < U} (t : Seed U hU) (a : Number d) (r : Oracle (steps U)) :=
  run (Nat.clog 2 U) t a r

def mistakes (hU : 0 < U) (y a : Number d) :=
  univ.filter (fun t : Seed U hU => less t a (truthful t y) ≠ decide (y < a))

theorem mistakes_card (hU : 0 < U) (hd : d+10 ≤ U) (y a : Number d) :
    (mistakes hU y a).card * U^32 ≤ Fintype.card (Seed U hU) := by
  simpa only [mistakes,less,run_truthful,compare] using error_count hd (prime_spec hU).2.1 y a

/-- Probability of a wrong answer under the uniform seed. -/
theorem error_probability (hU : 0 < U) (hd : d+10 ≤ U) (y a : Number d) :
    ((mistakes hU y a).card : ℝ) / Fintype.card (Seed U hU) ≤ 1 / (U:ℝ)^32 := by
  have hc : 0 < Fintype.card (Seed U hU) := Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast mistakes_card hU hd y a

/-- A simultaneous bound for all comparisons a search might use for a
fixed position. The chosen comparison may depend on earlier answers. -/
theorem union_bound (hU : 0 < U) (hd : d+10 ≤ U) (y : Number d) (s : Finset (Number d)) :
    (s.biUnion (mistakes hU y)).card * U^32 ≤ s.card * Fintype.card (Seed U hU) := by
  apply (Nat.mul_le_mul_right _ (card_biUnion_le ..)).trans
  rw [sum_mul]
  simpa using sum_le_sum (s := s) (fun a _ => mistakes_card hU hd y a)

/-- Lemma 8 with explicit seed, probe and request bounds. `only_reads`
justifies the probe bound, and `encodes` covers arbitrary reply masks. -/
theorem comparison_by_prefix_tests (hd : d+10 ≤ U) :
    ∃ hU : 0 < U,
      Fintype.card (Seed U hU) ≤ 2^(3584 * (Nat.clog 2 U)^2) ∧
      Fintype.card (Slot (steps U)) = 384 * Nat.clog 2 U + 1 ∧
      (requests (Nat.clog 2 U) (steps U)).card ≤ 2^11 * (2*U)^4608 ∧
      (∀ (t : Seed U hU) (a : Number d) (r : Oracle (steps U)) (mask : Slot (steps U) → Option Reply),
        (fun u => (mask u).map (fun b => (addresses (Nat.clog 2 U) (plan t a r) u,b)))
          ∈ requests (Nat.clog 2 U) (steps U)) ∧
      ∀ y a : Number d, ((mistakes hU y a).card : ℝ) / Fintype.card (Seed U hU) ≤
        1 / (U:ℝ)^32 := by
  have hU : 0 < U := by omega
  refine ⟨hU,tape_card (by omega) (prime_spec hU).2.2,?_,requests_poly (by omega),
    fun _ _ _ _ => encodes _ _ _,error_probability hU hd⟩
  rw [slots_card,steps]
  omega

end IntervalSums.Comparison
