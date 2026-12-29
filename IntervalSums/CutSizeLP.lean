/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The arc formulation at the rate in Theorem 11

Both branches give the two inclusions for the projected unit flow. The
readout may keep any additive family of original marginals. Its output
equations and the equalities of the flow conserve all these coordinates.
-/

namespace IntervalSums.CutSize
open Lower CutParameters CutLocal CutGraph CutPaths Mixed
noncomputable section

variable {V G Y C I D A E : Type} {n N : ℕ} [Fintype G] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype I] [Fintype Y] [Fintype D]
  [Nonempty C] [Nonempty I] [AddCommGroup E] [Module ℝ E]
  (X : CutParameters.Data Y C I D A n) {ε : ℝ} (P : Base (X.build ε) V G)
  (label : D → G → A) (e : Y → E) (orig : Fin (n+1) → G → E)

/-- Record the actual table, the per-coordinate width and number of rows,
and the projection of the two arc systems used in the theorem. -/
def Formulation (N : ℕ) (μ : I → ℝ) (p : Exponent) (t : ℝ) : Prop :=
  let M := X.build ε
  let H := convexHull ℝ (Set.range fun y => (e y, M.actual y))
  ∃ B : ℕ, Digits N B (1/ε) t ∧
    (Fintype.card (Fin (n+1) × Edge G C (X.g n) B):ℝ) + 1 ≤
      bound N (Fintype.card C) (1/ε) t ∧
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ((∃ b : ℝ, Approx X.query μ p ε H
        (CutGraph.project (P.expand B) (readout M T μ label orig) b)) ∨
       Approx X.query μ p ε H (free (P.passing B T) (readout M T 0 label orig)))

theorem finite
    (ha : ReadsArc (X.build ε) P.arc label)
    (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    {μ : I → ℝ} (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    {q : ℕ} (hq : 0 < q) {p : Exponent} (hp : Anchor.AtMost q p)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hN : 2 ≤ N) (hu : X.g n ≤ N)
    (hn : n+1 ≤ N) (hG : Fintype.card G ≤ N) (hm : Fintype.card I ≤ N) :
    Formulation X P label e orig N μ p
      (min (term (Fintype.card C) q (1/ε)) (logTwo N)) := by
  obtain ⟨B,hB,T,hT,h⟩ := CutGraph.compact X P label ha e orig he hμ hs hq hp hε h1
  have hd : 1 ≤ Fintype.card C := Fintype.card_pos
  have hw := digits_best hN hu hm hd hq hε h1 hB
  have hQ := (one_le_div hε).mpr h1
  have ht := le_min (term_one (P := q) hd hQ) (log_input hN)
  refine ⟨B,hw,rows G C hN hu hn hG hQ ht hw,T,hT,?_⟩
  split_ifs at h
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr h


/-- All norms use the same tables in this branch, and we need no price
inequality. This is valid even if the height is zero. -/
theorem uniform
    (ha : ReadsArc (X.build ε) P.arc label)
    (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hN : 2 ≤ N) (hu : X.g n ≤ N)
    (hn : n+1 ≤ N) (hG : Fintype.card G ≤ N) :
    let M := X.build ε
    ∃ B : ℕ, Digits N B (1/ε) (logTwo N) ∧
      (Fintype.card (Fin (n+1) × Edge G C (X.g n) B):ℝ) + 1 ≤
        bound N (Fintype.card C) (1/ε) (logTwo N) ∧
      ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
       ∀ μ : I → ℝ, (∀ i, 0 < μ i) → (∑ i, μ i) = 1 → ∀ p : Exponent,
         Approx X.query μ p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
           (free (P.passing B T) (readout M T 0 label orig)) := by
  obtain ⟨B,hB,T,hT,h⟩ := CutGraph.compact_uniform X P label ha e orig he hε h1
  have hw := digits_uniform hN hu hε hB
  exact ⟨B,hw,rows G C hN hu hn hG ((one_le_div hε).mpr h1)
    (log_input hN) hw,T,hT,h⟩


/-- Theorem 11, including the minimum, ceiling and maximum norm cases.
The constant 3335 in the exponent is independent of every parameter. -/
theorem formulation
    (ha : ReadsArc (X.build ε) P.arc label)
    (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    {μ : I → ℝ} (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (p : Exponent)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hN : 2 ≤ N) (hu : X.g n ≤ N)
    (hn : n+1 ≤ N) (hG : Fintype.card G ≤ N) (hm : Fintype.card I ≤ N) :
    Formulation X P label e orig N μ p (factor N (Fintype.card C) p (1/ε)) := by
  cases p with
  | one =>
    exact finite X P label e orig ha he hμ hs (Nat.zero_lt_one)
      (p := .one) le_rfl hε h1 hN hu hn hG hm
  | finite x hx =>
    exact finite X P label e orig ha he hμ hs (Nat.ceil_pos.mpr (zero_lt_one.trans hx))
      (p := .finite x hx) (Nat.le_ceil _) hε h1 hN hu hn hG hm
  | infty =>
    obtain ⟨B,hB,hr,T,hT,h⟩ := uniform X P label e orig ha he hε h1 hN hu hn hG
    exact ⟨B,hB,hr,T,hT,Or.inr (h μ hμ hs .infty)⟩

end
end IntervalSums.CutSize
