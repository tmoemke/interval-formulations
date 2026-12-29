/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting physical rows across an allocation family

The tuple contains a physical row for every upward, verification and grid
occurrence at every distance. Each occurrence may have its own root and
refinement parameters. We count the full product, so imposing further
agreement between entries cannot increase the bound.

First fix all headers. The resulting estimate holds in both parameter
regimes. A separate finite index can then select headers and allocations.
-/
namespace IntervalSums.Upper
open Finset Anchor.Subdivision Comparison.Pivot.Band Mixed Lower
noncomputable section

/-- Inputs of the physical naming scheme at one occurrence. -/
structure PhysicalHeader where
  d : ℕ
  f : ℕ
  c : Anchor.Cell

structure PhysicalHeaders (m : ℕ) where
  up : ∀ k : Fin (Full.cap m), Fin (1+k.val) → PhysicalHeader
  verify : Fin (Full.cap m) → Fin (m+1) → PhysicalHeader
  grid : Fin (Full.cap m) → Fin (m+1) → Fin (m+1) → PhysicalHeader

namespace Allocation
variable {a : ℕ} (B : Allocation a)

abbrev PhysicalRow (P k : ℕ) (H : PhysicalHeader) :=
  (Witness.header a (D P k) H.d H.f H.c).Row B (perfect a)

theorem physical_bound (P k : ℕ) (H : PhysicalHeader) :
    Finite (B.PhysicalRow P k H) ∧
      (Nat.card (B.PhysicalRow P k H) : ℝ) ≤ (2:ℝ)^(4 * (B.envelope P k : ℝ)) := by
  obtain ⟨hf,hc⟩ := physical_row_bound B P k H.d H.f H.c
  refine ⟨hf,?_⟩
  rw [← Nat.cast_ofNat (R := ℝ) (n := 4),← Nat.cast_mul,Real.rpow_natCast]
  exact_mod_cast hc

end Allocation

namespace AllocationFamily
variable {m : ℕ} (F : AllocationFamily m) (P : ℕ) (H : PhysicalHeaders m)

abbrev PhysicalAtDistance (k : Fin (Full.cap m)) :=
  (∀ i, (F.up k i).PhysicalRow P k (H.up k i)) ×
  (∀ i : Fin (m+1), (F.verify k i).PhysicalRow P k (H.verify k i)) ×
  (∀ t l : Fin (m+1), (F.grid k t l).PhysicalRow P k (H.grid k t l))

abbrev PhysicalRows := ∀ k, F.PhysicalAtDistance P H k

private def Bounded (A : Type) (cost : ℝ) : Prop :=
  Finite A ∧ (Nat.card A : ℝ) ≤ (2:ℝ)^(4 * cost)

private theorem pair {A B : Type} {a b : ℝ} (ha : Bounded A a) (hb : Bounded B b) :
    Bounded (A × B) (a+b) := by
  letI := ha.1
  letI := hb.1
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_prod,Nat.cast_mul,mul_add,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul ha.2 hb.2 (by positivity) (by positivity)

private theorem tuple {ι : Type} [Fintype ι] {A : ι → Type} {cost : ι → ℝ}
    (h : ∀ i, Bounded (A i) (cost i)) : Bounded (∀ i, A i) (∑ i, cost i) := by
  letI : ∀ i, Finite (A i) := fun i => (h i).1
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_pi,Nat.cast_prod,mul_sum,Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (h i).2)

private theorem tuple_range {n : ℕ} {A : Fin n → Type} {cost : ℕ → ℝ}
    (h : ∀ i : Fin n, Bounded (A i) (cost i)) :
    Bounded (∀ i, A i) (∑ i ∈ range n, cost i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact tuple h

private theorem physical_distance (k : Fin (Full.cap m)) :
    Bounded (F.PhysicalAtDistance P H k) ((F.envelopeTables P).atDistance k) := by
  rw [Tables.atDistance,add_assoc]
  refine pair (tuple fun i => (F.up k i).physical_bound P k (H.up k i)) ?_
  refine pair (tuple_range fun i => (F.verify k i).physical_bound P k (H.verify k i)) ?_
  exact tuple_range fun t => tuple_range fun l =>
    (F.grid k t l).physical_bound P k (H.grid k t l)

/-- All distances and positions, with no restriction on the headers or
on which sources have zero selected marks. -/
theorem physical_bound :
    Finite (F.PhysicalRows P H) ∧
      (Nat.card (F.PhysicalRows P H) : ℝ) ≤ (2:ℝ)^(4 * (F.envelopeTables P).bits) :=
  tuple_range (cost := (F.envelopeTables P).atDistance) (F.physical_distance P H)

theorem physical_finite : Finite (F.PhysicalRows P H) := (F.physical_bound P H).1

theorem physical_card :
    (Nat.card (F.PhysicalRows P H) : ℝ) ≤ (2:ℝ)^(4 * (F.envelopeTables P).bits) :=
  (F.physical_bound P H).2

end AllocationFamily

def physicalConstant (a : ℕ) : ℝ :=
  4 * (572000000 * Allocation.price * 68) * 2^(a+1)

/-- At the target resolution the row count alone needs no small-moment
assumption and has no dependence on the range of the header data. -/
theorem physical_target (a : ℕ) (p : Exponent) (n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q)
    (F : AllocationFamily (height a Q)) (H : PhysicalHeaders (height a Q)) :
    (Nat.card (F.PhysicalRows (moment p n Q) H) : ℝ) ≤
      (2:ℝ)^(physicalConstant a * (Q * logTwo (2 + beta p n Q))) := by
  have hp := zero_lt_one.trans_le hQ
  have hprice : 0 ≤ Allocation.price := by unfold Allocation.price; positivity
  apply (F.physical_card _ H).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have he := (F.envelopeTables (moment p n Q)).total hp hprice (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (height_bounds a hQ).2.1
    (zero_le_one.trans (rate_one p n hp))
  apply (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hh (by positivity))) (by norm_num : (0:ℝ) ≤ 4)).trans
  exact le_of_eq (by unfold physicalConstant rate; ring)

/-- A finite index can select the headers and allocations jointly. -/
abbrev PhysicalCatalogue {ι : Type} {m : ℕ} (P : ℕ)
    (F : ι → AllocationFamily m) (H : ι → PhysicalHeaders m) :=
  Σ i, (F i).PhysicalRows P (H i)

theorem physical_catalogue {ι : Type} [Finite ι] (a : ℕ) (p : Exponent) (n : ℕ)
    {Q : ℝ} (hQ : 1 ≤ Q) (F : ι → AllocationFamily (height a Q))
    (H : ι → PhysicalHeaders (height a Q)) :
    Finite (PhysicalCatalogue (moment p n Q) F H) ∧
      (Nat.card (PhysicalCatalogue (moment p n Q) F H) : ℝ) ≤
        (Nat.card ι : ℝ) * (2:ℝ)^(physicalConstant a * (Q * rate p n Q)) := by
  letI : Fintype ι := Fintype.ofFinite ι
  letI : ∀ i, Finite ((F i).PhysicalRows (moment p n Q) (H i)) :=
    fun i => (F i).physical_finite _ _
  refine ⟨inferInstance,?_⟩
  rw [PhysicalCatalogue,Nat.card_sigma,Nat.cast_sum,Nat.card_eq_fintype_card (α := ι)]
  apply (sum_le_card_nsmul _ _ _ (fun i _ => physical_target a p n hQ (F i) (H i))).trans
  rw [card_univ,nsmul_eq_mul,rate]

/-- Every occurrence at a given distance uses the same seed. -/
abbrev PhysicalSeeds (m P : ℕ) :=
  ∀ k : Fin (Full.cap m), Comparison.Seed (U P k) (pos_U P k)

theorem physical_seed_count (m P : ℕ) :
    (Nat.card (PhysicalSeeds m P) : ℝ) ≤ (2:ℝ)^(3584 * seeds P m) := by
  rw [PhysicalSeeds,Nat.card_pi,Nat.cast_prod,seeds,← Fin.sum_univ_eq_sum_range,mul_sum,
    Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
  intro k _
  obtain ⟨_,h,_⟩ := Comparison.comparison_by_prefix_tests (digits P k)
  rw [Nat.card_eq_fintype_card,← Nat.cast_ofNat (R := ℝ) (n := 3584),
    ← Nat.cast_pow,← Nat.cast_mul,Real.rpow_natCast]
  exact_mod_cast h

def seededConstant (a : ℕ) : ℝ :=
  physicalConstant a + 3584 * 80000000 * 2^(a+1)

/-- Count the actual copies indexed by comparison seeds, letting both
allocation and header data vary with the copy and with any finite external
index. That external index contributes exactly its cardinality as a factor
in the bound. -/
theorem seeded_catalogue {ι : Type} [Finite ι] (a : ℕ) (p : Exponent) (n : ℕ)
    {Q : ℝ} (hQ : 1 ≤ Q) (h : beta p n Q ≤ Real.sqrt Q)
    (F : ι × PhysicalSeeds (height a Q) (moment p n Q) → AllocationFamily (height a Q))
    (H : ι × PhysicalSeeds (height a Q) (moment p n Q) → PhysicalHeaders (height a Q)) :
    Finite (PhysicalCatalogue (moment p n Q) F H) ∧
      (Nat.card (PhysicalCatalogue (moment p n Q) F H) : ℝ) ≤
        (Nat.card ι : ℝ) * (2:ℝ)^(seededConstant a * (Q * rate p n Q)) := by
  obtain ⟨hf,hc⟩ := physical_catalogue a p n hQ F H
  refine ⟨hf,hc.trans ?_⟩
  rw [Nat.card_prod,Nat.cast_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right (physical_seed_count _ _) (by positivity)).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hP := (small_moment hQ h).trans (mul_le_mul_of_nonneg_left (cover a hQ) (by norm_num))
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have hm := (height_bounds a hQ).2.1.trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans hQ) hr)
      (by positivity))
  have hs := (seed_cost hP).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  unfold seededConstant
  linarith

/-- If the external data fit the overhead allowance, a polynomial in the
total number of rows and seed copies has the advertised asymptotic size.
The constants are independent of the choices of roots and allocations. -/
theorem physical_size (a b d e : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q → ∀ (ι : Type) [Finite ι],
      (Nat.card ι : ℝ) ≤
        (2:ℝ)^(d * (logTwo N + overhead (moment p n Q) (height a Q) b)) →
      ∀ (F : ι × PhysicalSeeds (height a Q) (moment p n Q) → AllocationFamily (height a Q))
        (H : ι × PhysicalSeeds (height a Q) (moment p n Q) → PhysicalHeaders (height a Q)),
      (Nat.card (PhysicalCatalogue (moment p n Q) F H) : ℝ)^e ≤
        (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C := by
  let c : ℝ := d * (1 + (81000000 + (1 + 6*(b:ℝ))^b) * 2^(a+1)) + seededConstant a
  refine ⟨⌈c * e⌉₊,?_⟩
  intro p n N Q hn hN hQ h ι _ hi F H
  apply le_trans _ (separate_input p hn hN hQ (c * e))
  rw [mul_right_comm c,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  apply (seeded_catalogue a p n hQ h F H).2.trans
  apply (mul_le_mul_of_nonneg_right hi (by positivity)).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hP := (small_moment hQ h).trans (mul_le_mul_of_nonneg_left (cover a hQ) (by norm_num))
  have hr := rate_one p n (zero_lt_one.trans_le hQ)
  have hres := (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^(height a Q)) hr).trans
    (resolution_rate a p hn hN hQ)
  have ho := (overhead_bound b hP).trans (mul_le_mul_of_nonneg_left hres (by positivity))
  have he : logTwo N ≤ target p n N Q := le_add_of_nonneg_left (by positivity)
  have hs : 0 ≤ seededConstant a := by
    unfold seededConstant physicalConstant Allocation.price
    positivity
  unfold c
  rw [add_mul,mul_assoc (d:ℝ),add_mul,one_mul,mul_assoc _ ((2:ℝ)^(a+1))]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add he ho) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (main_le p hn hN Q) hs)

end
end IntervalSums.Upper
