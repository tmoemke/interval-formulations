/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Header, skeleton and script counts for the two branches -/

namespace IntervalSums.Machine.GramLP
open Lower Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform
open Signed.Gram Signed.Gram.Parameters

variable {ι : Type} {n N R f : ι → ℕ} {p : ι → Power} {ε : ι → ℚ}

theorem depth_real {e : ℚ} (he : 0 < e) :
    depth 17 (1/e) = height 17 (1/(e:ℝ)) := by
  rw [depth_eq 17 (by positivity),Rat.cast_div,Rat.cast_one]

theorem order_real (q : Power) (n : ℕ) {e : ℚ} (he : 0 < e) :
    order q n (1/e) = moment q.real n (1/(e:ℝ)) := by
  rw [order_eq q n (by positivity),Rat.cast_div,Rat.cast_one]

theorem bTarget (c : ℝ) (hn : ∀ i, 2 ≤ n i) (hnN : ∀ i, n i ≤ N i)
    (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hN : Bound R N)
    (hf : ∀ i, (f i:ℝ) ≤
      (2:ℝ)^(c * Candidates.target (p i).real (n i) (N i) (1/(ε i:ℝ)))) :
    Bound R f := by
  apply bCandidates ⌈c⌉₊ he h1 hu hN
  intro i
  rw [Candidates.unfold_bound ((hn i).trans (hnN i))]
  have hQ : 1 ≤ 1/(ε i:ℝ) :=
    (one_le_div (by exact_mod_cast he i)).mpr (by exact_mod_cast h1 i)
  exact (hf i).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans
      (Candidates.target_parts (p i).real (hn i) (hnN i) hQ).1)))

theorem bGeneral (c : ℝ) (hn : ∀ i, 2 ≤ n i) (hnN : ∀ i, n i ≤ N i)
    (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hN : Bound R N)
    (hs : ∀ i, Parameters.useLocal (p i) (n i) (1/ε i) = false)
    (hf : ∀ i, (f i:ℝ) ≤ (2:ℝ)^(c * generalTarget (N i) (1/(ε i:ℝ)))) :
    Bound R f := by
  apply bTarget ((⌈c⌉₊:ℝ)*3) hn hnN he h1 hu hN
  intro i
  have hq := (one_le_div (he i)).mpr (h1 i)
  have hc := coded_case (p i) (n i) hq (hs i)
  rw [Rat.cast_div,Rat.cast_one] at hc
  have hQ : 1 ≤ 1/(ε i:ℝ) := by exact_mod_cast hq
  have ht := (general_parts ((hn i).trans (hnN i)) hQ).1
  apply (hf i).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_assoc]
  apply mul_le_mul (Nat.le_ceil _) _ (zero_le_one.trans ht) (Nat.cast_nonneg _)
  have hN' : 1 ≤ (N i : ℝ) := by exact_mod_cast (show 1 ≤ N i from
    (by decide : 1 ≤ 2).trans ((hn i).trans (hnN i)))
  unfold generalTarget Candidates.target
  linarith only [mul_le_mul_of_nonneg_left hc (zero_le_one.trans hQ),log_nonneg hN']

theorem bFullKey (e : ℕ) (hn : ∀ i, 2 ≤ n i) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hl : Bound R n)
    (hs : ∀ i, Parameters.useLocal (p i) (n i) (1/ε i) = true) :
    Bound R (fun i => Nat.card
      (FullKey (n i) (depth 17 (1/ε i)) (order (p i) (n i) (1/ε i)) e)) := by
  apply bTarget (localHeaderCost 17 e) hn (fun _ => le_rfl) he h1 hu hl
  intro i
  have hq := (one_le_div (he i)).mpr (h1 i)
  have hc := local_case (p i) (n i) hq (hs i)
  rw [Rat.cast_div,Rat.cast_one] at hc
  rw [depth_real (he i),order_real (p i) _ (he i)]
  exact small_header 17 (p i).real e (hn i) le_rfl (by exact_mod_cast hq) hc

theorem bSkeleton (e : ℕ) (hn : ∀ i, 2 ≤ n i) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hl : Bound R n)
    (hs : ∀ i, Parameters.useLocal (p i) (n i) (1/ε i) = false) :
    Bound R (fun i => Nat.card (Skeleton (n i) (depth 17 (1/ε i)) e)) := by
  obtain ⟨c,hc⟩ := skeleton_size 17 e
  apply bGeneral c hn (fun _ => le_rfl) he h1 hu hl hs
  intro i
  rw [depth_real (he i)]
  exact hc _ _ _ (hn i) le_rfl
    ((one_le_div (by exact_mod_cast he i)).mpr (by exact_mod_cast h1 i))

theorem bScripts (e : ℕ) (hn : ∀ i, 2 ≤ n i) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hu : Bound R (fun i => expansion (n i) (p i) (ε i))) (hl : Bound R n)
    (hs : ∀ i, Parameters.useLocal (p i) (n i) (1/ε i) = false) :
    Bound R (fun i => Nat.card (Candidates.Scripts (n i) (depth 17 (1/ε i)) e)) := by
  apply bGeneral (factor (16*e) 17 * 13) hn (fun _ => le_rfl) he h1 hu hl hs
  intro i
  rw [depth_real (he i)]
  have hQ : 1 ≤ 1/(ε i:ℝ) :=
    (one_le_div (by exact_mod_cast he i)).mpr (by exact_mod_cast h1 i)
  have h := scripts_real 17 e (B := Unit)
    (J := Location (height 17 (1/(ε i:ℝ))) e × Bool) (hn i) le_rfl hQ
    ((Nat.card_eq_fintype_card.symm).trans_le (location_bound _ _))
  rw [Nat.card_eq_fintype_card (α := Unit),Fintype.card_unit,Nat.cast_one,mul_one] at h
  exact h

end IntervalSums.Machine.GramLP
