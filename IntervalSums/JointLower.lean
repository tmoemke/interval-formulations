/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointLPDefinition
public import IntervalSums.UpperUniform
public import IntervalSums.EndpointLower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The same inequality budget in the lower-bound model

The output coordinates remain free in the lift. The matrix equations
are affine, and the only slacks are the auxiliary coordinates. This
retains the original inequality index set, even for empty regions.
-/
namespace IntervalSums.JointLP
open Classical Finset Mixed
noncomputable section

variable {n : ℕ} {S A I Z C : Type}

abbrev Output (n : ℕ) (A Z : Type) := ((Fin n × A) → ℝ) × (Z → ℝ)
abbrev Variables (n : ℕ) (A Z C : Type) := (C → ℝ) × Output n A Z
abbrev Fields (n : ℕ) (A Z C : Type) := Signed.Fields C (Signed.axes n A Z)

def entries (x : Variables n A Z C) : Fields n A Z C → ℝ :=
  Signed.pack 1 x.1 (Sum.elim x.2.1 x.2.2)

theorem entries_affine (x y : Variables n A Z C) (a b : ℝ) (h : a+b = 1)
    (j : Fields n A Z C) :
    entries (a • x + b • y) j = a * entries x j + b * entries y j := by
  rcases j with _|(_|(_|_))
  · simpa only [entries,Signed.pack,mul_one] using h.symm
  all_goals rfl

variable [Fintype A] [Fintype Z] [Fintype C]
    (row : Fields n A Z C → Fields n A Z C → ℝ)

def equations : Set (Variables n A Z C) :=
  {x | ∀ i, ∑ j, entries x j * row i j = 0}

theorem domain : Lower.AffineDomain (equations row) := by
  intro x hx y hy a b hab i
  simp only [entries_affine x y a b hab,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
    hx i,hy i,mul_zero,add_zero]


def form : Lower.Formulation (Variables n A Z C) C (Output n A Z) where
  equations := equations row
  domain := domain row
  slack i x := x.1 i
  affine := by intro i x y a b hab; rfl
  report := Prod.snd
  proj := by intros; rfl

theorem image_eq {K : Set (Output n A Z)}
    (hk : ∀ e v, (e,v) ∈ K ↔ ∃ w : C → ℝ, (∀ c, 0 ≤ w c) ∧
      ∀ i, ∑ j, Signed.pack 1 w (Sum.elim e v) j * row i j = 0) :
    (form row).image = K := by
  ext ⟨e,v⟩
  rw [hk]
  constructor
  · rintro ⟨⟨w,e',v'⟩,⟨h₁,h₂⟩,h⟩
    change (e',v') = (e,v) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨w,h₂,h₁⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨(w,e,v),⟨he,hw⟩,rfl⟩

variable [Fintype I] [Nonempty I] {μ : I → ℝ} {p : Exponent} {ε B : ℝ}

theorem formulation {P : Instance n A S I Z} (h : JointLP P μ p ε B) :
    ∃ (J : Type) (_ : Fintype J), (Fintype.card J : ℝ) ≤ B ∧
      ∃ L : Lower.Formulation (Variables n A Z J) J (Output n A Z),
        Approx (fun z => (P.addr z).index) μ p ε (jointHull P) L.image := by
  obtain ⟨J,inst,hb,r,K,ha,hk⟩ := h
  exact ⟨J,inst,hb,form r,(image_eq r hk).symm ▸ ha⟩


theorem letters {P : Instance n Bool S I Z} (h : JointLP P μ p ε B)
    (hall : ∀ w, P.Accepted w) : (n : ℝ) ≤ B := by
  obtain ⟨J,inst,hb,L,ha⟩ := h.formulation
  exact ((Nat.cast_le (α := ℝ)).mpr (Lower.cube_size P hall L ha)).trans hb

open Lower Lower.Endpoints

/-- Theorem 3 in the same model as the upper bound. Each count has
a distinct left endpoint and every binary word is accepted. -/
theorem lower_distinct :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε : ℝ), 0 < ε →
        let t := min (n:ℝ) (1/ε)
        t₀ ≤ t →
        ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
          Fintype.card D ≤ n ∧ Function.Injective (fun d => (q d).a) ∧
          (∀ i, ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
          ∀ B, JointLP (binary q) (uniform D) p ε B →
            max (n:ℝ) ((2:ℝ)^(c * t * logTwo (2 + beta p n t))) ≤ B := by
  obtain ⟨c,t₀,hc,ht,hmain⟩ := theorem_three
  refine ⟨c,t₀,hc,ht,?_⟩
  intro p n ε he t h
  obtain ⟨D,inst,hne,q,hD,hq,hi,hL⟩ := hmain p n ε he h
  refine ⟨D,inst,hne,q,hD,hq,hi,?_⟩
  intro B hl
  obtain ⟨J,inst',hb,L,ha⟩ := hl.formulation
  exact max_le (hl.letters (accepts q)) ((hL _ _ L ha).trans hb)

/-- Only binary words, integer scales and at most n uniformly weighted
queries are used. The lower bound includes the exact letter coordinates. -/
theorem lower :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε : ℝ), 0 < ε →
        let t := min (n:ℝ) (1/ε)
        t₀ ≤ t →
        ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
          Fintype.card D ≤ n ∧
          (∀ i, ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
          ∀ B, JointLP (binary q) (uniform D) p ε B →
            max (n:ℝ) ((2:ℝ)^(c * t * logTwo (2 + beta p n t))) ≤ B := by
  obtain ⟨c,t₀,hc,ht,hmain⟩ := lower_distinct
  refine ⟨c,t₀,hc,ht,?_⟩
  intro p n ε he t h
  obtain ⟨D,inst,hne,q,hD,_,hi,hL⟩ := hmain p n ε he h
  exact ⟨D,inst,hne,q,hD,hi,hL⟩

/-- Hard instances may also be chosen with both ends of each interval
among an arbitrarily prescribed ordered set of cuts. -/
theorem prescribed_lower_distinct :
    ∃ c Q₀ : ℝ, 0 < c ∧ 0 < Q₀ ∧ ∀ (p : Exponent) (Q : ℝ), Q₀ ≤ Q →
      ∀ (l n : ℕ) (f : Fin (l+1) ↪o Fin (n+1)), Q ≤ l+1 →
        ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
          Fintype.card D ≤ l ∧ Function.Injective (fun d => (q d).a) ∧
          (∀ i, (q i).a ∈ Set.range f ∧ (q i).b ∈ Set.range f ∧
            ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
          ∀ B, JointLP (binary q) (uniform D) p (1/Q) B →
            max (n:ℝ) ((2:ℝ)^(c * Q * logTwo (2 + beta p (l+1) Q))) ≤ B := by
  obtain ⟨c,Q₀,hc,ht,hmain⟩ := Lower.Endpoints.prescribed_distinct
  refine ⟨c,Q₀,hc,ht,?_⟩
  intro p Q hQ l n f hl
  obtain ⟨D,inst,hne,q,hD,hq,hi,hL⟩ := hmain p Q hQ l n f hl
  refine ⟨D,inst,hne,q,hD,hq,hi,?_⟩
  intro B h
  obtain ⟨J,inst',hb,L,ha⟩ := h.formulation
  exact max_le (h.letters (accepts q)) ((hL _ _ L ha).trans hb)

theorem prescribed_lower :
    ∃ c Q₀ : ℝ, 0 < c ∧ 0 < Q₀ ∧ ∀ (p : Exponent) (Q : ℝ), Q₀ ≤ Q →
      ∀ (l n : ℕ) (f : Fin (l+1) ↪o Fin (n+1)), Q ≤ l+1 →
        ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
          Fintype.card D ≤ l+1 ∧
          (∀ i, (q i).a ∈ Set.range f ∧ (q i).b ∈ Set.range f ∧
            ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
          ∀ B, JointLP (binary q) (uniform D) p (1/Q) B →
            max (n:ℝ) ((2:ℝ)^(c * Q * logTwo (2 + beta p (l+1) Q))) ≤ B := by
  obtain ⟨c,Q₀,hc,ht,hmain⟩ := prescribed_lower_distinct
  refine ⟨c,Q₀,hc,ht,?_⟩
  intro p Q hQ l n f hl
  obtain ⟨D,inst,hne,q,hD,_,hi,hL⟩ := hmain p Q hQ l n f hl
  exact ⟨D,inst,hne,q,by omega,hi,hL⟩

private theorem target_exponent (p : Exponent) (n : ℕ) {c t : ℝ} (hc : 0 < c)
    (ht : 0 < t) (hn : t ≤ n) :
    min (c/8) (1/2) * Upper.target p n n t ≤
      max (logTwo n) (c*t*Real.log (2+depth p n t)) := by
  let k := min (c/8) (1/2)
  have hn₁ : 1 ≤ n := Nat.cast_pos.mp (ht.trans_le hn)
  have hn₂ : 0 ≤ logTwo n := div_nonneg
    (Real.log_nonneg (by exact_mod_cast hn₁)) (Real.log_pos (by norm_num)).le
  have hr := Upper.rate_one p n ht
  have hk : 2*k * logTwo n ≤ logTwo n :=
    mul_le_of_le_one_left hn₂ (by unfold k; linarith [min_le_right (c/8) (1/2 : ℝ)])
  have hk' : 2*k * (t * Upper.rate p n t) ≤ c*t*Real.log (2+depth p n t) := by
    calc
      _ ≤ c/4 * (t * Upper.rate p n t) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold k
        linarith [min_le_left (c/8) (1/2 : ℝ)]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_left (change_base p n ht hn)
          (by positivity : 0 ≤ c/4*t)).trans_eq (by ring)
  change k * (t * Upper.rate p n t + logTwo n) ≤ _
  linarith only [hk.trans (le_max_left (logTwo n) (c*t*Real.log (2+depth p n t))),
    hk'.trans (le_max_right (logTwo n) (c*t*Real.log (2+depth p n t)))]

/-- The lower estimate on the same logarithmic scale as the upper
bound. This also covers zero error with t equal to the word length. -/
theorem target_lower :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε t : ℝ), 0 ≤ ε → t₀ ≤ t → t ≤ n → t * ε ≤ 1 →
        ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
          Fintype.card D ≤ n ∧
          (∀ i, ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
          ∀ B, JointLP (binary q) (uniform D) p ε B →
            (2:ℝ)^(c * Upper.target p n n t) ≤ B := by
  obtain ⟨c,t₀,hc,ht,hmain⟩ := matching_lower
  refine ⟨min (c/8) (1/2),t₀,by positivity,ht,?_⟩
  intro p n ε t he hs hn hb
  obtain ⟨m,M,A,E,hA,hn',hne,hD,hi,hL⟩ := hmain p n ε t he hs hn hb
  let q := Lower.query E hA hn'
  refine ⟨Count m M A,inferInstance,hne,q,hD,hi,?_⟩
  intro B hl
  obtain ⟨J,inst,hbudget,L,ha⟩ := hl.formulation
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (target_exponent p n hc (ht.trans_le hs) hn)).trans
  rcases max_choice (logTwo n) (c*t*Real.log (2+depth p n t)) with h|h
  · rw [h,Upper.exp_log ((ht.trans_le hs).trans_le hn)]
    exact hl.letters (accepts q)
  rw [h]
  exact (hL _ _ L ha).trans hbudget

end
end IntervalSums.JointLP

