/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ExpansionBounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An expanding list of triples

Count lists with a witness to small span. A witness consists of a set
of equations and a containing vertex set of the specified size. We sum
over lists before summing over witnesses, using the product formula for
the independent choices of triples. A list without a witness has many
vertices of odd degree on each small nonempty set of equations.
-/

namespace IntervalSums.Lower.Expansion
open Finset

abbrev Triple (n : ℕ) := ↥(powersetCard 3 (univ : Finset (Fin n)))
abbrev Graph (n : ℕ) := Fin (64 * n) → Triple n

variable {n : ℕ}

theorem triple_card (n : ℕ) : Fintype.card (Triple n) = n.choose 3 := by
  simp [Triple]

theorem graph_card (n : ℕ) : Fintype.card (Graph n) = (n.choose 3) ^ (64 * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, triple_card]

theorem contained (A : Finset (Fin n)) :
    ∑ t : Triple n, (if t.val ⊆ A then 1 else 0 : ℕ) = A.card.choose 3 := by
  rw [← sum_subtype (powersetCard 3 (univ : Finset (Fin n)))
    (p := fun u => u ∈ powersetCard 3 (univ : Finset (Fin n)))
    (fun _ => Iff.rfl) (fun u => if u ⊆ A then 1 else 0 : Finset (Fin n) → ℕ)]
  rw [← card_filter]
  have he : (powersetCard 3 (univ : Finset (Fin n))).filter (fun u => u ⊆ A) =
      powersetCard 3 A := by
    ext u
    simp [mem_powersetCard, and_comm]
  rw [he, card_powersetCard]

def hit (J : Finset (Fin (64 * n))) (A : Finset (Fin n)) (I : Graph n) : ℕ :=
  ∏ e, if e ∈ J then (if (I e).val ⊆ A then 1 else 0) else 1

theorem hit_count (J : Finset (Fin (64 * n))) (A : Finset (Fin n)) :
    ∑ I : Graph n, hit J A I =
      A.card.choose 3 ^ J.card * (n.choose 3) ^ (64 * n - J.card) := by
  let f := fun (e : Fin (64 * n)) (t : Triple n) =>
    if e ∈ J then (if t.val ⊆ A then 1 else 0) else (1 : ℕ)
  have he (e) : ∑ t, f e t = if e ∈ J then A.card.choose 3 else n.choose 3 := by
    by_cases h : e ∈ J
    · simpa only [f, if_pos h] using contained A
    · simp [f, h]
  refine Eq.trans (Fintype.prod_sum (κ := fun _ => Triple n) f).symm ?_
  simp only [he]
  rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, univ_inter, prod_const,
    prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

def witnesses (s : ℕ) (I : Graph n) : ℕ :=
  ∑ J ∈ powersetCard s (univ : Finset (Fin (64 * n))),
    ∑ A ∈ powersetCard (7 * s / 4) (univ : Finset (Fin n)), hit J A I

theorem count_witnesses (s : ℕ) :
    ∑ I : Graph n, witnesses s I =
      (64 * n).choose s * ((n.choose (7 * s / 4)) *
        (((7 * s / 4).choose 3) ^ s * (n.choose 3) ^ (64 * n - s))) := by
  unfold witnesses
  rw [sum_comm]
  have hcard {m k : ℕ} : (powersetCard k (univ : Finset (Fin m))).card = m.choose k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  conv_rhs => rw [← hcard (m := 64 * n) (k := s), ← hcard (m := n) (k := 7 * s / 4)]
  apply sum_const_nat
  intro J hJ
  rw [sum_comm]
  apply sum_const_nat
  intro A hA
  rw [hit_count, (mem_powersetCard.mp hA).2, (mem_powersetCard.mp hJ).2]

theorem few_witnesses (hn : 6 ≤ n) {s : ℕ} (hs : 0 < s) (h : D * s ≤ n) :
    2 ^ s * (∑ I : Graph n, witnesses s I) ≤ Fintype.card (Graph n) := by
  have hsn := (Nat.le_mul_of_pos_left s D_pos).trans h
  have hsm : s ≤ 64 * n := by omega
  rw [count_witnesses, graph_card]
  refine le_trans ?_ ((Nat.mul_le_mul_right ((n.choose 3) ^ (64 * n - s))
    (bad_bound hn hs h)).trans ?_)
  · simp only [mul_assoc, le_refl]
  · rw [← pow_add, Nat.add_sub_of_le hsm]

theorem no_witnesses (hn : 6 ≤ n) : ∃ I : Graph n,
    ∀ s, 0 < s → D * s ≤ n → witnesses s I = 0 := by
  have hc : 0 < Fintype.card (Graph n) := by
    rw [graph_card]
    exact pow_pos (Nat.choose_pos (by omega)) _
  have h : (∑ I : Graph n, ∑ i ∈ range (n / D), witnesses (i+1) I) <
      ∑ _ : Graph n, (1 : ℕ) := by
    rw [sum_comm, sum_const, smul_eq_mul, mul_one, card_univ]
    apply geometric hc
    intro i hi
    apply few_witnesses hn (Nat.succ_pos _)
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le D_pos).mp hi
  obtain ⟨I, _, hI⟩ := exists_lt_of_sum_lt h
  refine ⟨I, ?_⟩
  rintro (_|i) hs hlim
  · omega
  · have hi : i ∈ range (n / D) := mem_range.mpr
      ((Nat.le_div_iff_mul_le D_pos).mpr (by rwa [mul_comm]))
    have hle := single_le_sum (f := fun i => witnesses (i + 1) I) (fun _ _ => Nat.zero_le _) hi
    exact Nat.eq_zero_of_le_zero (hle.trans (Nat.le_of_lt_succ hI))

def degree (I : Graph n) (J : Finset (Fin (64 * n))) (i : Fin n) : ℕ :=
  (J.filter fun e => i ∈ (I e).val).card

theorem degree_sum (I : Graph n) (J : Finset (Fin (64 * n))) :
    ∑ i, degree I J i = J.card * 3 := by
  simp only [degree, card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro e _
  rw [← card_filter, filter_mem_eq_inter, univ_inter]
  exact (mem_powersetCard.mp (I e).property).2

theorem odd_count (I : Graph n) (J : Finset (Fin (64 * n))) :
    2 * (univ.filter fun i => 0 < degree I J i).card ≤
      J.card * 3 + (univ.filter fun i => Odd (degree I J i)).card := by
  rw [← degree_sum I J, card_filter, card_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : degree I J i = 1
  · rw [h, if_pos (by decide), if_pos (by decide)]
    decide
  · split_ifs <;> omega

theorem large_span (I : Graph n) (J : Finset (Fin (64 * n)))
    (hs : D * J.card ≤ n) (hw : witnesses J.card I = 0) :
    7 * J.card / 4 < (univ.filter fun i => 0 < degree I J i).card := by
  by_contra! hsmall
  have hd : 2 ≤ D := by unfold D; decide
  have hlim : 7 * J.card / 4 ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    have := (Nat.mul_le_mul_right J.card hd).trans hs
    omega
  obtain ⟨A, hA, hu, hc⟩ := exists_subsuperset_card_eq (subset_univ _) hsmall hlim
  have hh : hit J A I = 1 := by
    apply prod_eq_one
    intro e _
    by_cases he : e ∈ J
    · have hsub : (I e).val ⊆ A := by
        intro i hi
        exact hA (mem_filter.mpr ⟨mem_univ _, card_pos.mpr
          ⟨e, mem_filter.mpr ⟨he, hi⟩⟩⟩)
      simp [he, hsub]
    · simp [he]
  have h₁ := single_le_sum (f := fun A => hit J A I) (fun _ _ => Nat.zero_le _)
    (mem_powersetCard.mpr ⟨hu, hc⟩)
  have h₂ : (∑ A ∈ powersetCard (7 * J.card / 4) (univ : Finset (Fin n)), hit J A I) ≤
      witnesses J.card I := by
    apply single_le_sum (f := fun K =>
      ∑ A ∈ powersetCard (7 * J.card / 4) (univ : Finset (Fin n)), hit K A I)
    · exact fun _ _ => Nat.zero_le _
    · exact mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have : hit J A I ≤ witnesses J.card I := h₁.trans h₂
  rw [hh, hw] at this
  omega

theorem expanding (hn : 6 ≤ n) : ∃ I : Graph n, ∀ J : Finset (Fin (64 * n)),
    D * J.card ≤ n → J.card ≤ 2 * (univ.filter fun i => Odd (degree I J i)).card := by
  obtain ⟨I, hI⟩ := no_witnesses hn
  refine ⟨I, fun J hs => ?_⟩
  by_cases hj : 0 < J.card
  · have hspan := large_span I J hs (hI _ hj hs)
    have hodd := odd_count I J
    omega
  · omega

end IntervalSums.Lower.Expansion
