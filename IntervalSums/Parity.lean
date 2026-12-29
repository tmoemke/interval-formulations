/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Expansion
public import IntervalSums.ParitySystem

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A quadratic with negative signed expectation

The parameter D below is absolute. For all sufficiently large N one may take
k = N / D, so the nonnegative marginals reach a linear number of coordinates.
The construction is valid already for k ≥ 1 because the signed measure on
the extended cube is an injective pushforward.
-/
namespace IntervalSums.Lower
noncomputable section
open Finset Parity

namespace Parity
variable {N M m k : ℕ}

structure Witness (E : System m M) (φ : Bits m → ℝ) (k : ℕ) : Prop where
  sound : Sound E
  upper : ∀ z, Cube z → quadratic E z ≤ 9 * M
  mass : ∑ z, φ z = 1
  bound : ∀ z, |φ z| ≤ 1
  positive : PositiveTo φ k
  value : ∑ z, φ z * quadratic E (realBits z) = -(M:ℝ)/8

theorem of_expansion {I : Fin M → Finset (Fin N)} {c : Bits M}
    (h3 : ∀ e, (I e).card = 3) (hI : Expands I k) (hg : Gap I c) (hk : 1 ≤ k) :
    ∃ (E : System (N+M) M) (φ : Bits (N+M) → ℝ), Witness E φ k := by
  obtain ⟨E,hE⟩ := exists_models I c h3
  exact ⟨E, signed I c k, hE.sound h3 hg, fun _ h => hE.upper h3 h, signed_mass c hI,
    signed_bound c hI, signed_positive c hI h3, hE.signed_quadratic h3 hI hk⟩

theorem Witness.variation {E : System m M} {φ : Bits m → ℝ} (h : Witness E φ k) :
    ∑ z, |φ z| ≤ 2^m := by
  simpa [Bits, Fintype.card_fun] using
    sum_le_sum (s := univ) (fun z _ => h.bound z)

def normalized (E : System m M) (z : Bits m) := quadratic E (realBits z) / (9*M)

theorem Witness.normalized_range {E : System m M} {φ : Bits m → ℝ} (h : Witness E φ k)
    (hM : 0 < M) (z : Bits m) : normalized E z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg ((show (0:ℝ) ≤ M/8 by positivity).trans (h.sound _ (realBits_cube z)))
      (by positivity),
    (div_le_one (by positivity : 0 < (9:ℝ)*M)).mpr (h.upper _ (realBits_cube z))⟩

theorem Witness.normalized_value {E : System m M} {φ : Bits m → ℝ} (h : Witness E φ k)
    (hM : 0 < M) : ∑ z, φ z * normalized E z = -(1:ℝ)/72 := by
  simp only [normalized, ← mul_div_assoc, ← sum_div, h.value]
  have hm : (M : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Parity

/-- Lemma 16, with explicit dependence of the admissible arity on the
expansion constant. -/
theorem exists_parity_system :
    ∃ D : ℕ, 0 < D ∧ ∀ N k : ℕ, 6 ≤ N → 1 ≤ k → D*k ≤ N →
      ∃ (E : System (N + 64*N) (64*N)) (φ : Bits (N + 64*N) → ℝ), Witness E φ k := by
  obtain ⟨d,hd,h⟩ := exists_expanding_system
  refine ⟨d*12, by positivity, ?_⟩
  intro N k hN hk hdN
  obtain ⟨I,c,h3,hex,hgap⟩ := h N hN
  apply of_expansion (I := I) (c := c) h3 _ hgap hk
  intro J hJ
  apply hex J
  rw [mul_assoc] at hdN
  exact (Nat.mul_le_mul_left d hJ).trans hdN

/-- In particular, k is bounded below by the dimension divided by
an absolute constant. -/
theorem parity_base :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, C ≤ N →
      ∃ (k : ℕ) (E : System (N + 64*N) (64*N)) (φ : Bits (N + 64*N) → ℝ),
        N + 64*N ≤ C*k ∧ 4 ≤ k ∧ Witness E φ k := by
  obtain ⟨D,hD,h⟩ := exists_parity_system
  refine ⟨130*D, by positivity, ?_⟩
  intro N hN
  have hk : 4 ≤ N / D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
  obtain ⟨E,φ,hE⟩ := h N (N/D) (by omega) (by omega) (Nat.mul_div_le N D)
  refine ⟨N/D,E,φ,?_,hk,hE⟩
  have hdiv := Nat.mod_add_div N D
  have hmod := Nat.mod_lt N hD
  rw [mul_assoc]
  omega

end
end IntervalSums.Lower
