/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Grid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing cell readers by two integers

A nonempty key stores the dyadic exponent and the origin in units of
that dyadic length. The only other reader is the constant zero function.
Equality on all positions is equivalent to equality of keys. Thus a local
rule never needs to enumerate the function space of grid readers.
-/
namespace IntervalSums.Grid
open Finset
noncomputable section

abbrev Key := Option (ℕ × ℕ)

def reader (T : ℕ → ℝ) (R : ℕ) : Key → ℕ → ℕ
  | none => fun _ => 0
  | some (e,a) => fun v => cell (a * 2^e) ((2:ℝ)^e / R) (T v)

variable {T : ℕ → ℝ} {R : ℕ}

private theorem distant (hu : ∀ t : ℕ, (t:ℝ) ≤ T t) (x : ℝ) :
    ∃ t, x ≤ T t := ⟨⌈x⌉₊,(Nat.le_ceil x).trans (hu _)⟩

private theorem floor_spec (hR : 0 < R) (e a t : ℕ) (ht : a * (2:ℝ)^e ≤ T t) :
    let j := (reader T R (some (e,a)) t : ℝ)
    a * (2:ℝ)^e + j * ((2:ℝ)^e/R) ≤ T t ∧
      T t < a * (2:ℝ)^e + j * ((2:ℝ)^e/R) + (2:ℝ)^e/R :=
  cell_bounds ht (by positivity)

private theorem fine (hu : ∀ t : ℕ, (t:ℝ) ≤ T t) (hR : 0 < R)
    {e f : ℕ} (a b : ℕ) (he : e < f) :
    reader T R (some (e,a)) ≠ reader T R (some (f,b)) := by
  intro h
  have hw : 2 * ((2:ℝ)^e / R) ≤ (2:ℝ)^f/R := by
    rw [← mul_div_assoc,← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (by positivity)
  have hc : 0 ≤ (2:ℝ)^e/R := by positivity
  have hb : 0 ≤ b * (2:ℝ)^f := by positivity
  obtain ⟨t,ht⟩ := distant hu (max (b*(2:ℝ)^f) (2*(a*(2:ℝ)^e + (2:ℝ)^e/R)))
  obtain ⟨htb,hta⟩ := max_le_iff.mp ht
  have ha : a*(2:ℝ)^e ≤ T t := by linarith [show 0 ≤ a*(2:ℝ)^e by positivity]
  have hr := (floor_spec hR e a t ha).2
  rw [h] at hr
  have hh := mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg (α := ℝ) (reader T R (some (f,b)) t))
  linarith [(floor_spec hR f b t htb).1]

private theorem earlier (hu : ∀ t : ℕ, (t:ℝ) ≤ T t) (hR : 0 < R)
    (e : ℕ) {a b : ℕ} (ha : a < b) :
    reader T R (some (e,a)) ≠ reader T R (some (e,b)) := by
  intro h
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hd : (2:ℝ)^e/R ≤ 2^e := div_le_self (by positivity) hr
  have hb : (a:ℝ)+1 ≤ b := by exact_mod_cast ha
  have ht := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^e)
  obtain ⟨t,hv⟩ := distant hu (b*(2:ℝ)^e)
  have h₁ := (floor_spec hR e a t (by linarith [show 0 ≤ (2:ℝ)^e by positivity] : a*(2:ℝ)^e ≤ T t)).2
  rw [h] at h₁
  linarith [(floor_spec hR e b t hv).1]

private theorem distinct (hu : ∀ t : ℕ, (t:ℝ) ≤ T t) (hR : 0 < R) (e a : ℕ) :
    reader T R (some (e,a)) ≠ reader T R none := by
  intro h
  obtain ⟨t,ht⟩ := distant hu (a*(2:ℝ)^e + (2:ℝ)^e/R)
  have hv : a*(2:ℝ)^e ≤ T t := le_trans (le_add_of_nonneg_right (by positivity)) ht
  have hh := (floor_spec hR e a t hv).2
  rw [h] at hh
  simp only [reader,Nat.cast_zero,zero_mul,add_zero] at hh
  exact ht.not_gt hh

theorem reader_injective (hu : ∀ t : ℕ, (t:ℝ) ≤ T t) (hR : 0 < R) :
    Function.Injective (reader T R) := by
  rintro (_|⟨e,a⟩) (_|⟨f,b⟩) h
  · rfl
  · exact (distinct hu hR _ _ h.symm).elim
  · exact (distinct hu hR _ _ h).elim
  rcases lt_trichotomy e f with he|rfl|he
  · exact (fine hu hR a b he h).elim
  · rcases lt_trichotomy a b with ha|rfl|ha
    · exact (earlier hu hR _ ha h).elim
    · rfl
    · exact (earlier hu hR _ ha h.symm).elim
  · exact (fine hu hR b a he h.symm).elim

theorem coord_ge {D : Type*} [Fintype D] (n : ℕ) (w : D → ℝ) (cuts : Fin 3 → D → ℕ)
    (t : ℕ) : (t:ℝ) ≤ coord n w cuts t := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (div_nonneg (by positivity) (total_nonneg _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> first | exact abs_nonneg _ | exact le_rfl)

end
end IntervalSums.Grid
