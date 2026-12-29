/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutSizeSlots
public import IntervalSums.CutJoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The polynomial overhead in Corollary 16

If there are s tuples of prefixes and indices, state labels get one
tuple and edge labels get two. The scalar bound therefore increases
by at most s raised to twice its fixed polynomial degree. The only
extra inequality is the mean-price constraint in the projection.
-/

namespace IntervalSums.CutSize
open Lower CutParameters CutLocal CutGraph CutPaths CutCompose Mixed
noncomputable section

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {V G S J Z A Y C I D E : Type} {n N u B : ℕ}

private theorem size_algebra (v g k s : ℕ) (hs : 1 ≤ s) :
    k + v*s + g*(s*s) ≤ (k + v + g) * s^2 := by
  have he := Nat.mul_le_mul_left v (Nat.le_mul_of_pos_right s hs)
  have hk := Nat.le_mul_of_pos_right k (one_le_pow₀ hs (n := 2))
  nlinarith only [he,hk]

variable [Fintype V] [Fintype G] [Fintype J] [Fintype Z] [Fintype C] [DecidableEq C]

theorem expanded_size (n u B : ℕ) (V G J Z C : Type)
    [Fintype V] [Fintype G] [Fintype J] [Fintype Z] [Fintype C] [DecidableEq C] :
    CutJoint.size n (V × State C u B) (Edge G C u B) J Z ≤
      CutJoint.size n V G J Z * (Fintype.card (State C u B))^2 := by
  have hs : 1 ≤ Fintype.card (State C u B) := Fintype.card_pos
  unfold CutJoint.size Edge
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  have hw := size_algebra (Fintype.card V) (Fintype.card G)
    (n+1 + Fintype.card J + Fintype.card Z) _ hs
  nlinarith only [hw]

theorem expanded_bound (n u B : ℕ) (V G J Z C : Type)
    [Fintype V] [Fintype G] [Fintype J] [Fintype Z] [Fintype C] [DecidableEq C]
    (r : Exponent) (Q : ℝ) :
    CutJoint.bound r (n+1)
      (CutJoint.size n (V × State C u B) (Edge G C u B) J Z) Q ≤
    CutJoint.bound r (n+1) (CutJoint.size n V G J Z) Q *
      (Fintype.card (State C u B):ℝ)^(2*CutJoint.degree) := by
  have he := expanded_size n u B V G J Z C
  have hr := (Nat.cast_le (α := ℝ)).mpr he
  rw [Nat.cast_mul, Nat.cast_pow] at hr
  unfold CutJoint.bound
  rw [mul_assoc, pow_mul _ 2, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)


variable [Fintype I] [Nonempty I] [Nonempty J] [Fintype D] [AddCommGroup E] [Module ℝ E]
    (X : CutParameters.Data Y C I D A n) {ε : ℝ} (P : Base (X.build ε) V G)
    (W : Instance (n+1) G S J Z) (label : D → G → A) (e : Y → E) (orig : Fin (n+1) → G → E)

/-- Simultaneous approximation with an explicit row bound on the matrix.
The same matrix serves both inclusions. To recover the output we impose
one more inequality in the projection. -/
def JointLP (N : ℕ) (ν : J → ℝ) (r : Exponent) (η : ℝ)
    (μ : I → ℝ) (p : Exponent) (t : ℝ) : Prop :=
  let M := X.build ε
  let H := convexHull ℝ (Set.range fun y => ((e y,W.value (P.arc y)),M.actual y))
  let a := fun z => (W.addr z).index
  ∃ B : ℕ, Digits N B (1/ε) t ∧
    (Fintype.card (State C (X.g n) B):ℝ) ≤
      (N:ℝ) ^ (1666 * (Fintype.card C * (1/ε) * t)) ∧
    ∃ (T : Tables C I) (b : ℝ), (∀ c j, (T c j).length = 2^B) ∧
    ∃ K : Set ((((Fin (n+1) × Edge G C (X.g n) B) → ℝ)) × (Z → ℝ)),
      CutJoint.Matrix K (CutJoint.bound r (n+1) (CutJoint.size n V G J Z) (1/η) *
        (Fintype.card (State C (X.g n) B):ℝ)^(2*CutJoint.degree)) ∧
      let L := CutCompose.project (CutJoint.read (M := M) T μ label orig) b K
      JointCover a ν r η M.query μ p ε H L ∧ JointCover a ν r η M.query μ p ε L H


private theorem of_combined {ν : J → ℝ} {r : Exponent} {η : ℝ} {μ : I → ℝ} {p : Exponent}
    {t b : ℝ} {T : Tables C I}
    (hN : 2 ≤ N) (hu : X.g n ≤ N) (hQ : 1 ≤ 1/ε) (ht : 1 ≤ t)
    (hw : Digits N B (1/ε) t) (hT : ∀ c j, (T c j).length = 2^B)
    (hc : CutJoint.Combined (X.build ε) P W e orig label ν r η μ p ε B T b) :
    JointLP X P W label e orig N ν r η μ p t := by
  obtain ⟨K,⟨L,hL,hrows,row,hm⟩,h⟩ := hc
  exact ⟨B,hw,states C hN hu hQ ht hw,T,b,hT,K,
    ⟨L,hL,hrows.trans (expanded_bound n (X.g n) B V G J Z C r _),row,hm⟩,h⟩


variable [Nonempty C] [Fintype Y]

/-- Corollary 16. The scalar term has exactly the rate of Theorem 1 on
the original alphabet. Its additional factor is a fixed polynomial in
the number of possible counter states, bounded at the rate of Theorem 11. -/
theorem joint (hn : 1 ≤ n) (ν : J → ℝ)
    (hν : ∀ j, 0 < ν j) (ht : ∑ j, ν j = 1) (r : Exponent) {η : ℝ}
    (hη : 0 < η) (h1 : η ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (p : Exponent) (hε : 0 < ε) (he1 : ε ≤ 1) (ha : ReadsArc (X.build ε) P.arc label)
    (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    (hN : 2 ≤ N) (hu : X.g n ≤ N) (hm : Fintype.card I ≤ N) :
    JointLP X P W label e orig N ν r η μ p (factor N (Fintype.card C) p (1/ε)) := by
  have hd : 1 ≤ Fintype.card C := Fintype.card_pos
  have hQ := (one_le_div hε).mpr he1
  have hf (q : ℕ) (hq : 0 < q) (hp : Anchor.AtMost q p) :
      JointLP X P W label e orig N ν r η μ p
        (min (term (Fintype.card C) q (1/ε)) (logTwo N)) := by
    obtain ⟨B,hB,T,hT,h⟩ :=
      CutJoint.joint W X P hn ν hν ht r hη h1 μ hμ hs p hq hp hε he1 label ha e orig he
    exact of_combined X P W label e orig hN hu hQ
      (le_min (term_one hd hQ) (log_input hN)) (digits_best hN hu hm hd hq hε he1 hB) hT h
  cases p with
  | one => exact hf 1 Nat.zero_lt_one le_rfl
  | finite x hx => exact hf ⌈x⌉₊ (Nat.ceil_pos.mpr (zero_lt_one.trans hx)) (Nat.le_ceil _)
  | infty =>
    obtain ⟨B,hB,T,hT,h⟩ :=
      CutJoint.joint_uniform W X P hn ν hν ht r hη h1 μ hμ hs .infty hε he1 label ha e orig he
    exact of_combined X P W label e orig hN hu hQ (log_input hN)
      (digits_uniform hN hu hε hB) hT h

end
end IntervalSums.CutSize
