/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateFrameList
public import IntervalSums.GramLayerSize
public import IntervalSums.GramEnumerateRawCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Prefilter proposal counts across padded layers

A location needs its ordinary candidate budget plus an absence
symbol. The product over locations is bounded by the same aggregate
comparison estimate used for the physical row count.
-/
namespace IntervalSums.Signed.Gram.LayerPlan
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Anchor.Subdivision.Slice.Rational.Record

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ}

def prefilter (M : ℕ) (i : Source m) :=
  proposalCount (m-i.1.val/2) (D M i.1.val) (budget i).selected (budget i).excess
    (U M i.1.val) + 1

def proposals (m M : ℕ) := ∏ i : Source m, prefilter M i

theorem slot_le (p : LayerPlan n m M) (i : Source m) :
    Nat.card ((p i).Entry (budget i)) ≤ prefilter M i := by
  letI := ((budget i).physical_bound M i.1.val (p i).header).1
  letI := Fintype.ofFinite ((budget i).PhysicalRow M i.1.val (p i).header)
  rw [SlotPlan.Entry,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
  exact Nat.add_le_add_right
    (physical_le (p i).cell (budget i) M i.1.val (p i).d (p i).f) 1

theorem candidates_le (p : LayerPlan n m M) : p.candidates.length ≤ proposals m M := by
  letI : ∀ i, Fintype ((p i).Entry (budget i)) := fun i => (p i).alphabet _
  rw [length,Column,Nat.card_pi]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => slot_le p i)

theorem proposals_bound (m M : ℕ) :
    proposals m M ≤ 2^(1000*2^m + 3* ∑ i : Source m, envelopeAt M i) := by
  have hc (i : Source m) : prefilter M i ≤ 2^(1+3*envelopeAt M i) := by
    refine (Nat.add_le_add_right (proposals_le (budget i) M i.1.val) 1).trans ?_
    change 2^(3*envelopeAt M i)+1 ≤ _
    rw [pow_add,pow_one,two_mul]
    exact Nat.add_le_add_left Nat.one_le_two_pow _
  refine (prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun i _ => hc i)).trans ?_
  rw [prod_pow_eq_pow_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,← mul_sum]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (source_count m) _)

theorem envelope_sum (m P : ℕ) :
    ((∑ i : Source m, envelopeAt P i : ℕ) : ℝ) ≤ ((family m).envelopeTables P).bits := by
  rw [Fintype.sum_sigma,Tables.bits]
  let g (k : ℕ) := (∑ i, ((family m).up k i).envelope P k) +
    (∑ i : Fin (m+1), ((family m).verify k i).envelope P k) +
    ∑ t : Fin (m+1), ∑ l : Fin (m+1), ((family m).grid k t l).envelope P k
  have hh (k : Fin (Full.cap m)) :
      ∑ i : RawRole m k, envelopeAt P (m := m) ⟨k,i⟩ = g k := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,← add_assoc]
    rfl
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range g,Nat.cast_sum]
  apply sum_le_sum
  intro k _
  simp only [g,Tables.atDistance,AllocationFamily.envelopeTables,Nat.cast_sum,Nat.cast_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => (((family m).verify k i).envelope P k : ℝ)),
    Fin.sum_univ_eq_sum_range
      (fun t => ∑ l : Fin (m+1), (((family m).grid k t l).envelope P k : ℝ))]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro t _
  exact Fin.sum_univ_eq_sum_range (fun l => (((family m).grid k t l).envelope P k : ℝ)) (m+1)

theorem proposals_target (m M : ℕ) :
    (proposals m M : ℝ) ≤ (2:ℝ)^(1000*2^m+3*((family m).envelopeTables M).bits) := by
  apply (Nat.cast_le.mpr (proposals_bound m M)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    Nat.cast_ofNat]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (envelope_sum m M) (by norm_num)) _

end IntervalSums.Signed.Gram.LayerPlan

namespace IntervalSums.Signed.Gram.FramePlan
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit

variable {n m M e : ℕ}

def proposals (m M e : ℕ) :=
  (Fintype.card (PhysicalSeeds m M) * LayerPlan.proposals m M)^e

theorem candidates_le (p : FramePlan n m M e) :
    p.candidates.length ≤ proposals m M e := by
  letI : ∀ b, ∀ s, Fintype (p s b).Column := fun b s => (p s b).alphabet
  rw [length,Column,Nat.card_pi,proposals]
  conv_rhs => rw [← Fintype.card_fin e,← card_univ (α := Fin e),← prod_const]
  apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  intro b _
  rw [Nat.card_sigma]
  refine (sum_le_card_nsmul _ _ _ (fun s _ =>
    ((p s b).length.symm).trans_le ((p s b).candidates_le))).trans_eq ?_
  rw [card_univ,smul_eq_mul]

end IntervalSums.Signed.Gram.FramePlan
