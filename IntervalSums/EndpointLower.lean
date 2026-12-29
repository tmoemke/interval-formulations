/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Distinct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The lower bound with prescribed endpoints

An increasing injection on cuts describes the prescribed set. We use
the length-sensitive lower bound with t = Q/2 and the same number of
inequalities after restriction to the face of unused bits.
-/
namespace IntervalSums.Lower.Endpoints
open Mixed
noncomputable section

def HardOn {l n : ℕ} (f : Fin (l+1) ↪o Fin (n+1)) (p : Exponent) (ε r : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
    Fintype.card D ≤ l+1 ∧
    (∀ i, (q i).a ∈ Set.range f ∧ (q i).b ∈ Set.range f ∧
      ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
    ∀ (V I : Type) [Add V] [SMul ℝ V] [Fintype I] (L : Formulation V I (Point n D)),
      Approx id (uniform D) p ε (jointHull (binary q)) L.image → r ≤ Fintype.card I

theorem transplant {l n : ℕ} (f : Fin (l+1) ↪o Fin (n+1)) {p : Exponent}
    {ε r s : ℝ} (h : HardInstance p l ε r) (hs : s ≤ r) : HardOn f p ε s := by
  obtain ⟨m,M,A,E,hA,hn,hne,hD,hi,hL⟩ := h
  let q := Lower.query E hA hn
  refine ⟨Count m M A,inferInstance,hne,query f ∘ q,by omega,?_,?_⟩
  · intro j
    exact ⟨⟨(q j).a,rfl⟩,⟨(q j).b,rfl⟩,hi j⟩
  · intro V I _ _ _ L h
    exact hs.trans (hL _ _ (restrict f L) (transfer f q L h))

def DistinctHardOn {l n : ℕ} (f : Fin (l+1) ↪o Fin (n+1)) (p : Exponent) (ε r : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
    Fintype.card D ≤ l ∧ Function.Injective (fun i => (q i).a) ∧
    (∀ i, (q i).a ∈ Set.range f ∧ (q i).b ∈ Set.range f ∧
      ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
    ∀ (V I : Type) [Add V] [SMul ℝ V] [Fintype I] (L : Formulation V I (Point n D)),
      Approx id (uniform D) p ε (jointHull (binary q)) L.image → r ≤ Fintype.card I

theorem transplant_distinct {l n : ℕ} (f : Fin (l+1) ↪o Fin (n+1)) {p : Exponent}
    {ε r s : ℝ} (h : DistinctHard p l ε r) (hs : s ≤ r) : DistinctHardOn f p ε s := by
  obtain ⟨D,inst,hne,q,hD,hq,hi,hL⟩ := h
  refine ⟨D,inst,hne,query f ∘ q,hD,f.injective.comp hq,?_,?_⟩
  · intro j
    exact ⟨⟨(q j).a,rfl⟩,⟨(q j).b,rfl⟩,hi j⟩
  · intro V I _ _ _ L h
    exact hs.trans (hL _ _ (restrict f L) (transfer f q L h))

theorem beta_le (p : Exponent) {l : ℕ} {Q : ℝ} (hq : 0 < Q) (hl : 1 ≤ l) :
    beta p (l+1) Q ≤ beta p l (Q/2) := by
  have ha : (↑(l+1:ℕ) : ℝ) / Q ≤ l / (Q/2) := by
    have hg : (1:ℝ) ≤ l := by exact_mod_cast hl
    push_cast
    field_simp
    linarith
  have hb : logTwo (1+↑(l+1:ℕ)/Q) ≤ logTwo (1+l/(Q/2)) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (add_le_add le_rfl ha))
      (Real.log_pos (by norm_num)).le
  cases p with
  | one | finite => exact min_le_min le_rfl hb
  | infty => exact hb

/-- The lower half of Corollary 6. The prescribed l+1 cuts suffice
for at most l queries with pairwise distinct left endpoints. -/
theorem prescribed_distinct :
    ∃ c Q₀ : ℝ, 0 < c ∧ 0 < Q₀ ∧ ∀ (p : Exponent) (Q : ℝ), Q₀ ≤ Q →
      ∀ (l n : ℕ) (f : Fin (l+1) ↪o Fin (n+1)), Q ≤ l+1 →
        DistinctHardOn f p (1/Q) ((2:ℝ) ^ (c * Q * logTwo (2 + beta p (l+1) Q))) := by
  obtain ⟨c,t₀,hc,_,hmain⟩ := matching_distinct
  refine ⟨c/8,max 2 (2*t₀),by positivity,by positivity,?_⟩
  intro p Q hQ l n f hl
  obtain ⟨hq,ht⟩ := max_le_iff.mp hQ
  have hpos : 0 < Q := by linarith
  have hv : Q/2 ≤ l := by linarith
  have hl' : 1 ≤ l := by exact_mod_cast (show (1:ℝ) ≤ l by linarith)
  have he : Q/2 * (1/Q) ≤ 1 := by field_simp; linarith
  apply transplant_distinct f (hmain p l (1/Q) (Q/2) (by positivity) (by linarith) hv he)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hb := beta_le p hpos hl'
  have hn : 0 ≤ beta p (l+1) Q := by
    have hh : 0 ≤ logTwo (1+↑(l+1:ℕ)/Q) :=
      div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
        (Real.log_pos (by norm_num)).le
    cases p with
    | one => exact le_min zero_le_one hh
    | finite u hu => exact le_min (by linarith) hh
    | infty => exact hh
  have hj : logTwo (2 + beta p (l+1) Q) ≤ logTwo (2 + beta p l (Q/2)) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (add_le_add le_rfl hb))
      (Real.log_pos (by norm_num)).le
  have hu := hj.trans (change_base p l (by positivity) hv)
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c/8 * Q)).trans_eq (by ring)

theorem prescribed :
    ∃ c Q₀ : ℝ, 0 < c ∧ 0 < Q₀ ∧ ∀ (p : Exponent) (Q : ℝ), Q₀ ≤ Q →
      ∀ (l n : ℕ) (f : Fin (l+1) ↪o Fin (n+1)), Q ≤ l+1 →
        HardOn f p (1/Q) ((2:ℝ) ^ (c * Q * logTwo (2 + beta p (l+1) Q))) := by
  obtain ⟨c,Q₀,hc,ht,hmain⟩ := prescribed_distinct
  refine ⟨c,Q₀,hc,ht,?_⟩
  intro p Q hQ l n f hl
  obtain ⟨D,inst,hne,q,hD,_,hi,hL⟩ := hmain p Q hQ l n f hl
  exact ⟨D,inst,hne,q,by omega,hi,hL⟩

end
end IntervalSums.Lower.Endpoints
