/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBinLoss
public import IntervalSums.FlowSymmetrization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading physical endpoints with comparison walks

Use a single seed for both endpoints and for every cover. No
independence between the outcomes of their searches is needed.
-/
namespace IntervalSums.Upper.Uniform.Incidences
open Finset Classical Flow Comparison
noncomputable section

variable {J : Type} [Fintype J] (g : Incidences J)
    {d U : ℕ} {hU : 0 < U}

def levels (d : ℕ) := (g.realizes d).choose

def tests (d : ℕ) : Bins d (g.levels d) :=
  (g.realizes d).choose_spec.choose

theorem levels_le (d : ℕ) : g.levels d ≤ g.count :=
  (g.realizes d).choose_spec.choose_spec.1

theorem tests_bin (d : ℕ) (y : Number d) : (g.tests d).bin y = g.bin y.val :=
  congrFun (g.realizes d).choose_spec.choose_spec.2.1 y

def search (d : ℕ) (s : Seed U hU) (r : Oracle (steps U)) :=
  locate (fun b => less s ((g.tests d).cut b) r) 0 (g.levels d)

def estimate (s : Seed U hU) (y : Number d) :=
  g.search d s (truthful s y)

theorem estimate_le (s : Seed U hU) (y : Number d) : g.estimate s y ≤ g.count :=
  (locate_range (fun b => less s ((g.tests d).cut b) (truthful s y)) (Nat.zero_le _)).2.trans (g.levels_le d)

theorem estimate_eq {s : Seed U hU} {y : Number d} (hs : s ∉ (g.tests d).bad hU y) :
    g.estimate s y = g.bin y.val := by
  let B := g.tests d
  unfold estimate search
  rw [locate_correct (v := B.bin y) (f := fun b => less s ((g.tests d).cut b) (truthful s y)) (Nat.zero_le (g.levels d)) le_rfl (fun _ => B.good hs),min_eq_right (B.bin_le y),
    max_eq_right (Nat.zero_le _)]
  exact g.tests_bin d y

theorem bad_bound (hU : 0 < U) (hd : d+10 ≤ U) (y : Number d) (hc : 0 < g.count)
    (hu : g.count ≤ U) :
    (Law.uniform (Seed U hU)).avg (fun s =>
      if s ∈ (g.tests d).bad hU y then (1:ℝ) else 0) ≤ 1 / g.count := by
  let A := (g.tests d).bad hU y
  have he : A.card * g.count ≤ Fintype.card (Seed U hU) := by
    refine Nat.le_of_mul_le_mul_right ?_ hc
    rw [mul_assoc]
    have h : g.count * g.count ≤ U^32 := by
      rw [← sq]
      exact (Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right hU (by decide))
    apply le_trans (Nat.mul_le_mul_left _ h)
    rw [Nat.mul_comm (Fintype.card _)]
    exact ((g.tests d).bad_card hU hd y).trans (Nat.mul_le_mul_right _ (g.levels_le _))
  rw [Law.uniform_avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,
    univ_inter,inv_mul_le_iff₀ (by positivity),← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast he

def endpointLoss (l u : Number d) (s : Seed U hU) :=
  g.loss l.val u.val (g.estimate s l) (g.estimate s u)

theorem loss_bound (hU : 0 < U) (hd : d+10 ≤ U) (hc : 0 < g.count) (hr : g.count ≤ U)
    (l u : Number d) (hl : g.lo ≤ l.val) (hu : u.val ≤ g.hi) (hle : l.val ≤ u.val) :
    (Law.uniform (Seed U hU)).avg (g.endpointLoss l u) ≤ 4 * g.mass / g.count := by
  let f (y : Number d) (s : Seed U hU) := if s ∈ (g.tests d).bad hU y then (1:ℝ) else 0
  let L := Law.uniform (Seed U hU)
  have he (s : Seed U hU) : g.endpointLoss l u s ≤
      2 * g.mass / g.count + g.mass * (f l s + f u s) := by
    have ha := g.mass_nonneg
    have h := g.loss_le hl hu (g.estimate s l) (g.estimate s u)
    have hb : 0 ≤ 2 * g.mass / g.count := by positivity
    unfold endpointLoss f
    split_ifs with h₁ h₂ h₃
    · linarith
    · linarith
    · linarith
    rw [g.estimate_eq h₁,g.estimate_eq h₃,add_zero,mul_zero,add_zero]
    exact g.loss_correct hl hu hle hc
  refine le_trans (L.avg_mono (g := fun s => 2 * g.mass / g.count + g.mass * (f l s + f u s)) fun i _ => he (L.draw i)) ?_
  rw [L.avg_add,L.avg_const (Law.uniform_normal _),L.avg_scale,L.avg_add]
  have hb (y : Number d) : L.avg (f y) ≤ 1 / g.count := g.bad_bound hU hd y hc hr
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add (hb l) (hb u)) g.mass_nonneg)) (le_of_eq ?_)
  ring

end
end IntervalSums.Upper.Uniform.Incidences
