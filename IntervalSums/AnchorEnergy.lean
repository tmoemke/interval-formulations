/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorCells
public import IntervalSums.AnchorMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Energy of an interaction and summation over the shifts

An interaction has a list of anchor incidences, which may contain the same
query more than once. Its budget B is the sum of the participating block
lengths multiplied by the corresponding height weight divided by n.
The normalized step size r is the reciprocal of the resolution.
-/

namespace IntervalSums.Anchor
open Finset Flow Mixed
noncomputable section

theorem comparison {s S q a j a' j' m : ℝ} (hs : 0 < s) (hS : S ≤ 2*s)
    (hq : 0 < q) (hm : 0 ≤ m) (ha : |a - a'| ≤ (1+m)*S/q) (hj : |j-j'| ≤ S/q) :
    |answer s a j - answer s a' j'| ≤ 2 * (2+m) / q := by
  apply (clip_dist _ _).trans
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_div_iff₀ hs hq]
  rw [abs_le, le_div_iff₀ hq, ← neg_div, div_le_iff₀ hq] at ha hj
  rw [← abs_of_pos hq, ← abs_mul, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hS hm]

variable {A I J R X : Type} {P : ℕ} {r B : ℝ}

private theorem estimate (hm : 0 ≤ B) :
    (2 * (2 + B)) ^ P ≤ 8 ^ P * (1 + B ^ P) := by
  rcases le_total B 1 with h | h
  · have hh : 1 ≤ 1 + B ^ P := le_add_of_nonneg_right (pow_nonneg hm _)
    exact (pow_le_pow_left₀ (by positivity) (show 2 * (2+B) ≤ 8 by linarith) P).trans
      (le_mul_of_one_le_right (by positivity) hh)
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(2+B))
      (show 2*(2+B) ≤ 8*B by linarith) P
    rw [mul_pow 8 B] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

structure Interaction (A : Type) [Fintype A] (P : ℕ) (r B : ℝ) where
  weight : A → ℝ
  error : A → ℝ
  marks : A → ℝ
  lost : A → Bool
  weight_nonneg : ∀ i, 0 ≤ weight i
  error_nonneg : ∀ i, 0 ≤ error i
  marks_nonneg : ∀ i, 0 ≤ marks i
  error_le : ∀ i, if lost i then error i ≤ 1 else error i ≤ 2 * (2 + marks i) * r
  mass : ∑ i, weight i ≤ B
  ambiguity : ∑ i, weight i * marks i ^ P ≤ 4 * B
  failure : (∑ i, if lost i then weight i else 0) ≤ 8 * B * r ^ P

variable [Fintype A]

theorem Interaction.energy (u : Interaction A P r B) (hP : 0 < P) (hr : 0 ≤ r) :
    ∑ i, u.weight i * u.error i ^ P ≤ B * (128 * r) ^ P := by
  have hb : 0 ≤ B := (sum_nonneg (fun i _ => u.weight_nonneg i)).trans u.mass
  let c := (8 : ℝ) ^ P * r ^ P
  have hc : 0 ≤ c := by unfold c; positivity
  have step (i : A) : u.weight i * u.error i ^ P ≤ (if u.lost i then u.weight i else 0) +
      (u.weight i + u.weight i * u.marks i ^ P) * c := by
    have hu := u.error_le i
    have hw := u.weight_nonneg i
    have hm := u.marks_nonneg i
    split at hu
    · rename_i h
      rw [if_pos h]
      have hh := pow_le_pow_left₀ (u.error_nonneg i) hu P
      rw [one_pow] at hh
      exact (mul_le_of_le_one_right hw hh).trans (le_add_of_nonneg_right (by positivity))
    · rename_i h
      rw [if_neg h, zero_add]
      have hh := pow_le_pow_left₀ (u.error_nonneg i) hu P
      rw [mul_pow (2*(2+u.marks i)) r] at hh
      refine (mul_le_mul_of_nonneg_left (hh.trans
        (mul_le_mul_of_nonneg_right (estimate hm) (pow_nonneg hr P))) hw).trans_eq ?_
      unfold c
      ring
  refine le_trans (sum_le_sum fun i _ => step i) ?_
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib]
  refine le_trans (add_le_add u.failure
    (mul_le_mul_of_nonneg_right (add_le_add u.mass u.ambiguity) hc)) ?_
  have h8 : (8 : ℝ) ≤ 8 ^ P := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hP
  have h16 : (6 : ℝ) ≤ 16 ^ P := by
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hP
    norm_num at hh
    linarith
  calc
    _ ≤ 8 ^ P * B * r ^ P + (B + 4*B) * c :=
      add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hb)
        (pow_nonneg hr _)) _
    _ = 6 * (B * c) := by unfold c; ring
    _ ≤ 16 ^ P * (B * c) := mul_le_mul_of_nonneg_right h16 (mul_nonneg hb hc)
    _ = _ := by unfold c; rw [show (128 : ℝ) = 16*8 by norm_num, mul_pow, mul_pow]; ring

variable [Fintype I] [Fintype J] [Fintype R]

/-- Every increment can occur in multiple interactions on one tree.
Its expected number of uses is controlled by the two shift inequalities. -/
theorem sum_interactions {d : ℝ} (hd : 0 ≤ d) (L : Law X)
    (b : R → ℝ) (hb : ∀ i, 0 ≤ b i) (h4 : ∑ i, b i ≤ 4)
    (count : X → J → R → ℝ)
    (hc : ∀ i, L.avg (fun x => ∑ j, count x j i) ≤ 4 * d) :
    L.avg (fun x => ∑ j, ∑ i, b i * count x j i) ≤ 16 * d := by
  have he (x : X) : (∑ j, ∑ i, b i * count x j i) =
      ∑ i, b i * ∑ j, count x j i := by simp only [mul_sum]; exact sum_comm
  simp only [he]
  rw [Law.avg_sum (f := fun i x => b i * ∑ j, count x j i)]
  calc
    _ = ∑ i, b i * L.avg (fun x => ∑ j, count x j i) := by
      simp only [Law.avg, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ i, b i * (4 * d) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hb i)
    _ = (∑ i, b i) * (4 * d) := (sum_mul ..).symm
    _ ≤ 16 * d := by nlinarith

omit [Fintype I] [Fintype J] [Fintype R] in
theorem four_events {d : ℝ} (L : Law X) (e : X → ℝ) (event : Fin 4 → X → Bool)
    (hs : ∀ x, 0 < e x → ∃ j, event j x = true)
    (hp : ∀ j, L.avg (fun x => if event j x then 1 else 0) ≤ 2 * d) :
    L.avg (fun x => if 0 < e x then 1 else 0) ≤ 8 * d := by
  have hm (x) : (if 0 < e x then (1 : ℝ) else 0) ≤ ∑ j, if event j x then 1 else 0 := by
    have hn (j) (_ : j ∈ (univ : Finset (Fin 4))) : 0 ≤ (if event j x then (1 : ℝ) else 0) :=
      by split <;> simp
    split
    · rename_i h
      obtain ⟨j, hj⟩ := hs x h
      simpa only [hj, if_true] using single_le_sum hn (mem_univ j)
    · exact sum_nonneg hn
  apply (L.avg_mono (g := fun x => ∑ j, if event j x then 1 else 0) fun i _ => hm (L.draw i)).trans
  rw [Law.avg_sum (f := fun j x => if event j x then 1 else 0)]
  refine (sum_le_sum fun j _ => hp j).trans_eq ?_
  simp
  ring

/-- All distributional hypotheses are frequencies of individual shift
events. No independence of shifts, ranks or anchor errors is assumed. -/
theorem mean_from_shifts [Nonempty I] {μ : I → ℝ} {p : Exponent} (hP : 0 < P)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) (hp : AtMost P p)
    (L : Law X) (K : ℕ) {q : ℝ} (hq : 0 < q)
    (e : ℕ → I → X → ℝ) (he : ∀ k i x, 0 ≤ e k i x)
    (event : ℕ → I → Fin 4 → X → Bool)
    (hs : ∀ k ≤ K, ∀ i x, 0 < e k i x → ∃ j, event k i j x = true)
    (hv : ∀ k ≤ K, ∀ i j, L.avg (fun x => if event k i j x then 1 else 0) ≤ 2 * frequency k)
    (b : R → ℝ) (hb : ∀ i, 0 ≤ b i) (h4 : ∑ i, b i ≤ 4)
    (count : ℕ → X → J → R → ℝ)
    (hc : ∀ k ≤ K, ∀ i, L.avg (fun x => ∑ j, count k x j i) ≤ 4 * frequency k)
    (u : ∀ k x j, Interaction A P (unitError q k) (∑ i, b i * count k x j i))
    (hu : ∀ k ≤ K, ∀ x, (∑ i, μ i * e k i x ^ P) ≤
      ∑ j, ∑ a, (u k x j).weight a * (u k x j).error a ^ P) :
    outer μ p (fun i => ∑ k ∈ range (K+1), L.avg (e k i)) ≤ 6144 / q := by
  apply mean hP hμ h1 hp L K hq e he
  · exact fun k hk i => four_events L (e k i) (event k i) (hs k hk i) (hv k hk i)
  intro k hk
  let c := (128 * unitError q k) ^ P
  have hcn : 0 ≤ c := by unfold c unitError; positivity
  have hwt := sum_interactions (by unfold frequency; positivity : 0 ≤ frequency k)
    L b hb h4 (count k) (hc k hk)
  have heq : ∑ i, μ i * L.avg (fun x => e k i x ^ P) =
      L.avg (fun x => ∑ i, μ i * e k i x ^ P) := by
    simp only [Law.avg, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [heq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hwt hcn)
  rw [Law.avg, Law.avg, sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (L.nonneg _)
  exact (hu k hk (L.draw i)).trans (sum_le_sum
    fun j _ => (u k (L.draw i) j).energy hP (by unfold unitError; positivity))

end
end IntervalSums.Anchor
