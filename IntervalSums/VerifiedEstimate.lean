/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.VerifierAnswer
public import IntervalSums.RoutedSource
public import IntervalSums.PhysicalEstimate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error of sampled source ranks from the local verifier checks

The comparison transcript need agree with the physical verifiers only
on positive-weight occurrences. The source weights can depend on the
seed. A single retained mark suffices to recover the total source mass
across seeds, without matching individual occurrences.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band Decorated
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Cell}
    {J I : Type} [Fintype J] [Fintype I] (α r : I → ℝ)
    {σ : J → Seed U hU → ℝ} (hp : ∀ j t, 0 ≤ σ j t)
    {n H E k : ℕ} {A S Y Z B : Type} [Fintype A] [Fintype S] [Fintype B]
    {P : Instance n A S Y Z} {X : Fin n → A → ℕ} {δ : ℝ} {R : Rules B}
    {turn : B → Fin (2^k)} {h : ℕ} {T : ℕ → ℝ} (y : J → Seed U hU → Answers a U)

section Comparison
variable {z : J → ℕ → ℝ} {g : J → ℝ}
    {W : ∀ j, Witness (z j) D a d f (perfect a).size (g j) c}
    {hz : ∀ j, Monotone (z j)} (L : Routed W hz σ turn h T P X δ H E R)

include L hp in
theorem Routed.verified_charge
    (hy : ∀ j t, 0 < σ j t → (W j).LocalChecks (hz j) α r t (y j t))
    (t₀ : Seed U hU) (hd : d+10 ≤ U) (hn : D^4 ≤ U) :
    (∑ t, ∑ j, σ j t * ∑ i, mismatch α r ((W j).positions i)
      ((W j).decoded (hz j) α r t (y j t) i)) ≤
      Fintype.card (Seed U hU) * (2 * (∑ j, σ j t₀) * Grid.total α) := by
  refine le_trans (le_of_eq ?_) (L.charge α r hp t₀ hd hn)
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  rcases (hp j t).eq_or_lt with he|hs
  · rw [← he,zero_mul,zero_mul]
  rw [(W j).verified_reply (hz j) α r t _ (hy j t hs)]
  rfl

include L in
theorem Routed.total_eq (ha : 0 < a) (t t₀ : Seed U hU) :
    (∑ j, σ j t) = ∑ j, σ j t₀ := by
  have hsize : 0 < (perfect a).size := by
    rw [perfect_size]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ) < 2) ha.ne')
  let i : Fin (perfect a).size := ⟨0,hsize⟩
  let key (j : J) := ((W j).leaf (hz j) i,(W j).value (hz j) i)
  have he (v : Name a D f × Number d) (u : Seed U hU) :
      (∑ j with key j = v, σ j u) = sampledMass W hz σ v.1 i u v.2 := by
    simp only [sampledMass,sum_filter,key,Prod.ext_iff]
  rw [← sum_fiberwise univ key,← sum_fiberwise univ key]
  refine sum_congr rfl fun v _ => ?_
  rw [he,he,L.recover,L.recover,L.seed i v.1 v.2 t t₀]

end Comparison

section Ranks

private theorem pointwise {B : Marks.Block}
    (W : Witness (coords B a T) D a (localBits D) f (perfect a).size (2^f) c)
    (ht : Separated T) (cut : I → ℕ) (hc : ∀ i, α i ≠ 0 → B.lo ≤ cut i ∧ cut i ≤ B.hi)
    (v : Fin (perfect a).size → ℝ) :
    (∑ i, |α i| * |(B.rank (cut i) : ℝ) - pivotEstimate B a v (T (cut i))|) ≤
      (B.width / (2:ℝ)^a) * ((Grid.total α +
        ∑ i, |α i| * (W.toBlockDescription.ambiguous (cut i) : ℝ)) +
        ∑ l, mismatch α (T ∘ cut) (W.positions l) (v l)) := by
  have hsub :
      (∑ i, |α i| * |(B.rank (cut i) : ℝ) - pivotEstimate B a W.positions (T (cut i))|) ≤
        (B.width / (2:ℝ)^a) * (Grid.total α +
          ∑ i, |α i| * (W.toBlockDescription.ambiguous (cut i) : ℝ)) := by
    rw [Grid.total,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : α i = 0
    · simp [hi]
    have he := W.toBlockDescription.error ht (hc i hi)
    rw [Band.estimate_eq,Nat.cast_pow,Nat.cast_ofNat] at he
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)
  rw [mul_add]
  refine le_trans ?_ (add_le_add hsub (Band.estimate_bound B a α (T ∘ cut) W.positions v))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le ..) (abs_nonneg _)

variable {M : J → Marks.Block}
    {W : ∀ j, Witness (coords (M j) a T) D a (localBits D) f (perfect a).size (2^f) c}
    {hz : ∀ j, Monotone (coords (M j) a T)}
    (L : Routed W hz σ turn h T P X δ H E R)
    (cut : I → ℕ) (ht : Separated T) (hw : ∀ j, (M j).width = 2^h)
    (hc : ∀ j i, α i ≠ 0 → (M j).lo ≤ cut i ∧ cut i ≤ (M j).hi)
    (hy : ∀ j t, 0 < σ j t → (W j).LocalChecks (hz j) α (T ∘ cut) t (y j t))
    (hd : localBits D + 10 ≤ U) (hn : D^4 ≤ U) (t₀ : Seed U hU)

include L hp ht hw hc hy hd hn

/-- This form also covers resolution one, which has no internal mark
from which to recover the total source mass. -/
theorem Routed.verified_rank_bound :
    (∑ t, ∑ j, σ j t * ∑ i, |α i| * |((M j).rank (cut i) : ℝ) -
        pivotEstimate (M j) a ((W j).decoded (hz j) α (T ∘ cut) t (y j t)) (T (cut i))|) ≤
      ((2:ℝ)^h / 2^a) *
        ((∑ t, ∑ j, σ j t * (Grid.total α +
            ∑ i, |α i| * ((W j).toBlockDescription.ambiguous (cut i) : ℝ))) +
          Fintype.card (Seed U hU) * (2 * (∑ j, σ j t₀) * Grid.total α)) := by
  have he := L.verified_charge α (T ∘ cut) hp y hy t₀ hd hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add,mul_left_comm ((2:ℝ)^h / 2^a)]
  apply mul_le_mul_of_nonneg_left _ (hp j t)
  have he' := pointwise α (W j) ht cut (hc j)
    ((W j).decoded (hz j) α (T ∘ cut) t (y j t))
  rw [hw j,Nat.cast_pow,Nat.cast_ofNat] at he'
  exact he'

/-- For at least one internal mark the three rank steps can be charged
to the total source mass of any reference seed. The ambiguity still
uses the actual subdivision at each occurrence. -/
theorem Routed.rank_bound (ha : 0 < a) :
    (∑ t, ∑ j, σ j t * ∑ i, |α i| * |((M j).rank (cut i) : ℝ) -
        pivotEstimate (M j) a ((W j).decoded (hz j) α (T ∘ cut) t (y j t)) (T (cut i))|) ≤
      ((2:ℝ)^h / 2^a) *
        (Fintype.card (Seed U hU) * (3 * (∑ j, σ j t₀) * Grid.total α) +
          ∑ t, ∑ j, σ j t * ∑ i, |α i| * ((W j).toBlockDescription.ambiguous (cut i) : ℝ)) := by
  refine (L.verified_rank_bound α hp y cut ht hw hc hy hd hn t₀).trans_eq ?_
  have he (t : Seed U hU) :
      (∑ j, σ j t * Grid.total α) = (∑ j, σ j t₀) * Grid.total α := by
    rw [← sum_mul,L.total_eq ha t t₀]
  simp only [mul_add,sum_add_distrib,he,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem Routed.physical_rank_bound (ha : 0 < a) (hD : 2 ≤ D)
    (hg : (2:ℝ)^f / 2^a ≤ (2:ℝ)^(D-2)) :
    (∑ t, ∑ j, σ j t * ∑ i, |α i| * |((M j).rank (cut i) : ℝ) -
        pivotEstimate (M j) a ((W j).decoded (hz j) α (T ∘ cut) t (y j t)) (T (cut i))|) ≤
      Fintype.card (Seed U hU) * (3 * ((2:ℝ)^h / 2^a) * (∑ j, σ j t₀) * Grid.total α) := by
  have he (j) := (W j).toBlockDescription.physical_exact ht hD
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hg)
  refine (L.rank_bound α hp y cut ht hw hc hy hd hn t₀ ha).trans_eq ?_
  simp only [he,Nat.cast_zero,mul_zero,sum_const_zero,add_zero]
  ring

end Ranks
end
end IntervalSums.Anchor.Subdivision.Witness
