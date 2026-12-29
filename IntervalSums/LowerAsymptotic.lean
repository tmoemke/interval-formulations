/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The matching lower bound from a family of hard matrices

The formulation type, variable space, affine equations and projection
are universally quantified after the interval queries have been chosen.
The height and block constants are independent of the exponent, length,
error, and formulation.
-/

namespace IntervalSums.Lower
open Mixed Parameters
noncomputable section

/-- Input to the parameter calculation. The matrix bound is written
without negative powers or division by a large quantity. -/
def MatrixFamily : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ k H : ℕ, 4 ≤ k → 4 ≤ H →
    ∃ E : System (d*k + 64*(d*k)) (64*(d*k)), Sound E ∧
      ∀ (T : Type) [Fintype T], Factors T (matrix (A := 2^H) E) →
        (Real.sqrt H / 2)^k ≤ 72 * (Fintype.card T : ℝ) * 6^(d*k + 64*(d*k))

theorem integer_scales {m M A n : ℕ} (E : System m M) (hA : 0 < A) (hn : m*A ≤ n)
    (j : Count m M A) : ∃ s : ℕ, 0 < s ∧ ((padded E hA hn).query j).scale = s := by
  rcases j with i|⟨e,p,s,t⟩
  · exact ⟨1,by decide, (Nat.cast_one (R := ℝ)).symm⟩
  have he : ((E e).src p).val < ((E e).dst p).val := (E e).lt p
  refine ⟨((E e).dst p).val - ((E e).src p).val,Nat.sub_pos_of_lt he,?_⟩
  rw [Nat.cast_sub he.le]
  rfl

/-- A binary instance with at most `n` counts. We retain the concrete
data describing the blocks and the equations inside the existential. -/
def HardInstance (p : Exponent) (n : ℕ) (ε r : ℝ) : Prop :=
  ∃ (m M A : ℕ) (E : System m M) (hA : 0 < A) (hn : m*A ≤ n)
    (_ : Nonempty (Count m M A)),
      Fintype.card (Count m M A) ≤ n ∧
      (∀ j, ∃ s : ℕ, 0 < s ∧ ((padded E hA hn).query j).scale = s) ∧
      ∀ (V I : Type) [Add V] [SMul ℝ V] [Fintype I] (L : Formulation V I (Output n m M A)),
        Approx id (uniform (Count m M A)) p ε (jointHull (padded E hA hn)) L.image →
          r ≤ Fintype.card I

theorem hard_instance_of_matrix {d k H H₀ n : ℕ} {t ε : ℝ} {p : Exponent}
    (hd : 0 < d) (hk : 4 ≤ k) (h₀ : 4 ≤ H₀)
    (hlarge : 32 * (504 * (6:ℝ)^(65*d))^4 ≤ H₀)
    (hH : H = H₀ + ⌊depth p n t / 2⌋₊)
    (ht : 0 < t) (hn : t ≤ n) (hε : 0 ≤ ε) (he : t * ε ≤ 1)
    (hk₁ : cost (449*d) H₀ * k ≤ t) (hk₂ : t ≤ 2 * cost (449*d) H₀ * k)
    {E : System (d*k + 64*(d*k)) (64*(d*k))} (hE : Sound E)
    (hr : ∀ (T : Type) [Fintype T], Factors T (matrix (A := 2^H) E) →
      (Real.sqrt H / 2)^k ≤ 72 * (Fintype.card T : ℝ) * 6^(d*k + 64*(d*k))) :
    HardInstance p n ε ((2:ℝ) ^
      ((1 / (8 * cost (449*d) H₀)) * t * Real.log (2 + depth p n t))) := by
  let m := d*k + 64*(d*k)
  let M := 64*(d*k)
  let A := 2^H
  let R := m + 6*M
  have hq := (depth_properties p n ht).1
  have hh := (height h₀ hH hq).1
  have hA : 2 ≤ A := by
    exact (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : 0 < m := by unfold m; positivity
  have hM : m ≤ 36*M := by unfold m M; omega
  have hR : R = 449*d*k := by unfold R m M; ring
  obtain ⟨hsize,hbud⟩ := fits p h₀ hH (show A = 2^H from rfl) ht hn hε he hk₁ hR
  have hv : m*A ≤ n := by
    apply le_trans _ hsize
    exact Nat.mul_le_mul (Nat.le_add_right ..)
      ((show A ≤ A^1 by simp).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hD : Fintype.card (Count m M A) ≤ n := by
    apply le_trans _ hsize
    rw [card_count,show R = m + 6*M from rfl,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ..) _))
  letI : Nonempty (Count m M A) := ⟨.inl ⟨0,hm⟩⟩
  refine ⟨m,M,A,E,by omega,hv,inferInstance,hD,integer_scales E _ hv,?_⟩
  intro V I _ _ _ L ha
  have hp : 0 < m + 6*M := by omega
  have hb := (mul_le_mul_of_nonneg_left (allowance_le m M A hA hp p hε)
    (by norm_num : (0:ℝ) ≤ 288)).trans hbud
  obtain ⟨hs,⟨F⟩⟩ := padded_factor hE hA hv hM hp L hb ha
  have hcard : Fintype.card (Terms m M A I) ≤ 7 * Fintype.card I := by
    rw [card_terms]
    have := Fintype.card_pos (α := Count m M A)
    omega
  have hcard' : (Fintype.card (Terms m M A I) : ℝ) ≤ 7 * (Fintype.card I : ℝ) := by
    exact_mod_cast hcard
  have hn' : 0 < (n:ℝ) := ht.trans_le hn
  have hs' : 0 < Fintype.card I := (Nat.cast_pos.mp hn').trans_le hs
  have hh' : (Real.sqrt H / 2)^k ≤ 504 * (Fintype.card I : ℝ) * 6^(65*d*k) := by
    apply (hr _ F).trans
    rw [show 65*d*k = d*k + 64*(d*k) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc : 0 < cost (449*d) H₀ := by unfold cost; positivity
  exact exponent hc ht hk₂ hq hs' (absorb h₀ hlarge hH hq (by omega) hh')

/-- Uniform in the exponent, including infinity. The hypotheses on `t`
also permit zero error with `t = n`. -/
def MatchingLower : Prop :=
  ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
    ∀ (p : Exponent) (n : ℕ) (ε t : ℝ), 0 ≤ ε → t₀ ≤ t → t ≤ n → t * ε ≤ 1 →
      HardInstance p n ε ((2:ℝ) ^ (c * t * Real.log (2 + depth p n t)))

theorem MatrixFamily.matching (h : MatrixFamily) : MatchingLower := by
  obtain ⟨d,hd,hfamily⟩ := h
  obtain ⟨H₀,hlarge⟩ := exists_nat_gt (max (4:ℝ) (32 * (504 * (6:ℝ)^(65*d))^4))
  have h₀ : 4 ≤ H₀ := by exact_mod_cast (le_max_left _ _).trans hlarge.le
  let C := cost (449*d) H₀
  have hc : 0 < C := by unfold C cost; positivity
  refine ⟨1 / (8*C),4*C,by positivity,by positivity,?_⟩
  intro p n ε t hε ht hn he
  let k := ⌊t/C⌋₊
  let H := H₀ + ⌊depth p n t / 2⌋₊
  have hk : 4 ≤ k := Nat.le_floor ((le_div_iff₀ hc).mpr (by push_cast; exact ht))
  have hh : 4 ≤ H := h₀.trans (Nat.le_add_right ..)
  obtain ⟨_,hk₁,hk₂⟩ := choose_blocks hc (by linarith : 2*C ≤ t) (show k = ⌊t/C⌋₊ from rfl)
  obtain ⟨E,hE,hr⟩ := hfamily k H hk hh
  exact hard_instance_of_matrix hd hk h₀ ((le_max_right _ _).trans hlarge.le) rfl
    (by linarith) hn hε he hk₁ hk₂ hE hr

/-- The formulation with the paper's choice of `t`. -/
theorem MatchingLower.min_error (h : MatchingLower) :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε : ℝ), 0 < ε →
        let t := min (n:ℝ) (1/ε)
        t₀ ≤ t → HardInstance p n ε ((2:ℝ) ^ (c * t * Real.log (2 + depth p n t))) := by
  obtain ⟨c,t₀,hc,ht,hmain⟩ := h
  refine ⟨c,t₀,hc,ht,?_⟩
  intro p n ε hε t h
  exact hmain p n ε t hε.le h (min_le_left ..) ((le_div_iff₀ hε).mp (min_le_right ..))

end
end IntervalSums.Lower
