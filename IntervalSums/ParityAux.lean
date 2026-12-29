/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ParityLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Attaching the auxiliary bits

The pushforward along the assignment extended by its majority bits is
injective, so the bound on each point mass is preserved. A cylinder fixing
at most k bits pulls back to a test on at most 3k original bits.
-/
namespace IntervalSums.Lower.Parity
open Finset
noncomputable section
open Classical

variable {N M k : ℕ} (I : Fin M → Finset (Fin N)) (c : Bits M)

def count (z : Bits N) (e : Fin M) := ((I e).filter fun i => z i).card

def extend (z : Bits N) : Bits (N+M) :=
  Fin.append z fun e => decide (2 ≤ count I z e)

def readSet : Fin (N+M) → Finset (Fin N) := Fin.append (fun i => {i}) I

def required (σ : Pattern (N+M)) :=
  (univ.filter fun i => σ i ≠ none).biUnion (readSet I)

def signed (k : ℕ) (u : Bits (N+M)) :=
  ∑ z : Bits N, if extend I z = u then raw I c k z else 0

@[simp] theorem extend_left (z : Bits N) (i : Fin N) :
    extend I z (Fin.castAdd M i) = z i := Fin.append_left _ _ _

@[simp] theorem extend_right (z : Bits N) (e : Fin M) :
    extend I z (Fin.natAdd N e) = decide (2 ≤ count I z e) := Fin.append_right _ _ _

theorem extend_injective : Function.Injective (extend I) := by
  intro z y he
  ext i
  simpa only [extend_left] using congrFun he (Fin.castAdd M i)

theorem readSet_card (h3 : ∀ e, (I e).card = 3) (j : Fin (N+M)) :
    (readSet I j).card ≤ 3 := by
  refine Fin.addCases (fun i => ?_) (fun e => ?_) j
  · simp [readSet, Fin.append_left]
  · simp [readSet, Fin.append_right, h3]

theorem count_eq {z y : Bits N} {e : Fin M} (h : ∀ i ∈ I e, z i = y i) :
    count I z e = count I y e := by
  unfold count
  congr 1
  apply filter_congr
  intro i hi
  rw [h i hi]

theorem extend_eq {z y : Bits N} (j : Fin (N+M))
    (h : ∀ i ∈ readSet I j, z i = y i) : extend I z j = extend I y j := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun e => ?_) j
  · simp [readSet, Fin.append_left]
  · simp only [readSet, Fin.append_right, extend_right]
    intro he
    rw [count_eq I he]

theorem required_card (h3 : ∀ e, (I e).card = 3) {σ : Pattern (N+M)} (hσ : arity σ ≤ k) :
    (required I σ).card ≤ 3*k := by
  unfold required
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun j _ => readSet_card I h3 j)).trans
  rw [sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left 3 hσ

theorem fits_local (σ : Pattern (N+M)) :
    Local (required I σ) (fun z => if Fits σ (extend I z) then 1 else 0) := by
  intro z y h
  have he (j : Fin (N+M)) (b : Bool) (hj : σ j = some b) :
      extend I z j = extend I y j := by
    exact extend_eq I j fun i hi => h i (mem_biUnion.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _, by simp [hj]⟩,hi⟩)
  have ht : Fits σ (extend I z) ↔ Fits σ (extend I y) :=
    ⟨fun hz j b hj => (he j b hj).symm.trans (hz j b hj),
      fun hy j b hj => (he j b hj).trans (hy j b hj)⟩
  simp only [ht]

theorem signed_sum (f : Bits (N+M) → ℝ) :
    ∑ u, signed I c k u * f u = ∑ z, raw I c k z * f (extend I z) := by
  simp only [signed, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

variable {I}

theorem signed_mass (hI : Expands I k) : ∑ u, signed I c k u = 1 := by
  simpa [raw_mass c hI] using signed_sum (k := k) I c (fun _ => 1)

theorem signed_bound (hI : Expands I k) (u : Bits (N+M)) :
    |signed I c k u| ≤ 1 := by
  by_cases hu : ∃ z, extend I z = u
  · obtain ⟨z,rfl⟩ := hu
    simpa [signed, (extend_injective I).eq_iff] using raw_bound c hI z
  · push Not at hu
    simp [signed, hu]

theorem signed_positive (hI : Expands I k) (h3 : ∀ e, (I e).card = 3) :
    PositiveTo (signed I c k) k := by
  intro σ hσ
  have h := raw_positive c hI (required_card I h3 hσ) (fits_local I σ) (by intro z; split <;> simp)
  have he := signed_sum (k := k) I c (fun u => if Fits σ u then 1 else 0)
  rw [← he] at h
  simpa [cylinder, mul_ite] using h

end
end IntervalSums.Lower.Parity
