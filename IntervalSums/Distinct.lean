/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Endpoints

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Distinct interval counts by inserting zeros

We retain the original independent sampling proof for the parity equations.
Instead of excluding pairs of indices already used by another equation, we
separate all left endpoints after constructing the hard instance.

For each query, insert a position just before its old first position. Order
ties by a fixed numbering of queries. Start each new interval at its own
inserted position. On the face where all inserted positions are zero the
counts agree, and restricting a lift adds only equations. In particular any
family of D counts on l bits transfers to l+D bits with the same weights,
error and number of inequalities.
-/
namespace IntervalSums.Lower
open Finset Mixed
noncomputable section

namespace Endpoints.Distinct

variable {l n : ℕ} {D : Type} [Fintype D] (q : D → Query l)
    (h : l + Fintype.card D ≤ n)

/-- Insertions up to and including a cut. -/
private def through (j : ℕ) := univ.filter fun d => (q d).a.val ≤ j

/-- Insertions strictly before the one for d, in lexicographic order. -/
private def earlier (d : D) := univ.filter fun e =>
  (q e).a.val < (q d).a.val ∨
    ((q e).a.val = (q d).a.val ∧ Fintype.equivFin D e < Fintype.equivFin D d)

private theorem through_le {j k : ℕ} (hj : j ≤ k) :
    (through q j).card ≤ (through q k).card := by
  apply card_le_card
  intro d hd
  simp only [through,mem_filter,mem_univ,true_and] at hd ⊢
  exact hd.trans hj

/-- The cut just after the insertions at j and just before old bit j. -/
def cuts : Fin (l+1) ↪o Fin (n+1) :=
  .ofStrictMono (fun j => ⟨j.val + (through q j.val).card, by
    have := card_le_univ (through q j.val)
    omega⟩) (by
      intro i j hij
      exact Nat.add_lt_add_of_lt_of_le hij (through_le q (show i.val ≤ j.val from hij.le)))

def left (d : D) : Fin (n+1) :=
  ⟨(q d).a.val + (earlier q d).card, by
    have := card_le_univ (earlier q d)
    omega⟩

private theorem left_le (d : D) : left q h d ≤ cuts q h (q d).a := by
  apply Nat.add_le_add_left
  apply card_le_card
  intro e he
  simp only [earlier,through,mem_filter,mem_univ,true_and] at he ⊢
  omega

/-- Padding does not change which retained bits lie before a left endpoint. -/
theorem before_left (d : D) (i : Fin l) :
    (keep (cuts q h) i).val < (left q h d).val ↔ i.val < (q d).a.val := by
  constructor
  · intro hi
    have hc : cuts q h i.castSucc < cuts q h (q d).a := lt_of_lt_of_le hi (left_le q h d)
    exact (cuts q h).lt_iff_lt.mp hc
  · intro hi
    have sub : through q i.val ⊆ earlier q d := by
      intro e he
      simp only [through,earlier,mem_filter,mem_univ,true_and] at he ⊢
      exact Or.inl (he.trans_lt hi)
    exact Nat.add_lt_add_of_lt_of_le hi (card_le_card sub)

private theorem left_lt_of_start_lt {d e : D} (hlt : (q d).a < (q e).a) :
    left q h d < left q h e := by
  have hsub : earlier q d ⊆ earlier q e := by
    intro i hi
    simp only [earlier,mem_filter,mem_univ,true_and] at hi ⊢
    omega
  exact Nat.add_lt_add_of_lt_of_le hlt (card_le_card hsub)

private theorem left_lt_of_tie {d e : D} (he : (q d).a = (q e).a)
    (hlt : Fintype.equivFin D d < Fintype.equivFin D e) :
    left q h d < left q h e := by
  have hsub : earlier q d ⊂ earlier q e := by
    constructor
    · intro i hi
      simp only [earlier,mem_filter,mem_univ,true_and,he] at hi ⊢
      exact hi.imp_right fun h' => ⟨h'.1,h'.2.trans hlt⟩
    · intro hsub
      have hd := hsub (show d ∈ earlier q e by simp [earlier,he,hlt])
      simp [earlier] at hd
  exact Nat.add_lt_add_of_le_of_lt (congrArg Fin.val he).le (card_lt_card hsub)

/-- The construction even gives distinct left endpoints. -/
theorem left_injective : Function.Injective (left q h) := by
  intro d e hde
  rcases lt_trichotomy (q d).a (q e).a with hlt|he|hgt
  · exact False.elim ((left_lt_of_start_lt q h hlt).ne hde)
  · rcases lt_trichotomy (Fintype.equivFin D d) (Fintype.equivFin D e) with hlt|hi|hgt
    · exact False.elim ((left_lt_of_tie q h he hlt).ne hde)
    · exact (Fintype.equivFin D).injective hi
    · exact False.elim ((left_lt_of_tie q h he.symm hgt).ne hde.symm)
  · exact False.elim ((left_lt_of_start_lt q h hgt).ne hde.symm)

def separate (d : D) : Query n :=
  ⟨left q h d,cuts q h (q d).b,
    (left_le q h d).trans_lt ((cuts q h).strictMono (q d).lt),(q d).scale,(q d).pos⟩

theorem value (w : Word n Bool) (hw : zero (cuts q h) (letters w)) :
    (binary (separate q h)).value w = (binary q).value (trim (cuts q h) w) := by
  funext d
  change answer (q d).scale
    ((binary (separate q h)).rank w (left q h d))
    ((binary (separate q h)).rank w (cuts q h (q d).b)) = _
  rw [rank_at (cuts q h) q _ w hw (q d).a _ (before_left q h d),
      rank_at (cuts q h) q _ w hw (q d).b _ (fun i =>
        show cuts q h i.castSucc < cuts q h (q d).b ↔ i.castSucc < (q d).b
          from (cuts q h).lt_iff_lt)]
  rfl

/-- Any lift for the separated counts restricts to a lift for the
original counts. The inequality index type I is unchanged. -/
theorem transfer [Nonempty D] {V I : Type} [Add V] [SMul ℝ V]
    {μ : D → ℝ} {p : Exponent} {ε : ℝ} (L : Formulation V I (Point n D))
    (ha : Approx id μ p ε (jointHull (binary (separate q h))) L.image) :
    Approx id μ p ε (jointHull (binary q)) (restrict (cuts q h) L).image :=
  transfer_of_value (cuts q h) q _ (value q h) L ha

end Endpoints.Distinct

open Endpoints

/-- Uniformly weighted clipped counts, one per interval. Injectivity
of the left endpoint implies injectivity of the pair of endpoints. -/
def DistinctHard (p : Exponent) (n : ℕ) (ε r : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
    Fintype.card D ≤ n ∧ Function.Injective (fun d => (q d).a) ∧
    (∀ i, ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
    ∀ (V I : Type) [Add V] [SMul ℝ V] [Fintype I] (L : Formulation V I (Endpoints.Point n D)),
      Approx id (uniform D) p ε (jointHull (binary q)) L.image → r ≤ Fintype.card I

theorem DistinctHard.mono {p : Exponent} {n : ℕ} {ε r s : ℝ}
    (hh : DistinctHard p n ε r) (hs : s ≤ r) : DistinctHard p n ε s := by
  obtain ⟨D,inst,hne,q,hD,hq,hi,hL⟩ := hh
  exact ⟨D,inst,hne,q,hD,hq,hi,fun V I _ _ _ L h => hs.trans (hL V I L h)⟩

theorem HardInstance.separate {p : Exponent} {l n : ℕ} {ε r : ℝ}
    (hh : HardInstance p l ε r) (hn : l+l ≤ n) : DistinctHard p n ε r := by
  obtain ⟨m,M,A,E,hA,hv,hne,hD,hi,hL⟩ := hh
  let q := Lower.query E hA hv
  have h : l + Fintype.card (Count m M A) ≤ n := by omega
  refine ⟨Count m M A,inferInstance,hne,Distinct.separate q h,by omega,
    Distinct.left_injective q h,hi,?_⟩
  intro V I _ _ _ L ha
  exact hL _ _ (restrict (Distinct.cuts q h) L) (Distinct.transfer q h L ha)

/-- Halving the length and reducing t by a factor three leaves enough
room for all insertions and can only increase the inner logarithm. -/
theorem matching_distinct :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε t : ℝ), 0 ≤ ε → t₀ ≤ t → t ≤ n → t * ε ≤ 1 →
        DistinctHard p n ε ((2:ℝ) ^ (c * t * Real.log (2 + depth p n t))) := by
  obtain ⟨c,t₀,hc,_,hmain⟩ := matching_lower
  refine ⟨c/3,max 2 (3*t₀),by positivity,by positivity,?_⟩
  intro p n ε t hε ht hn he
  obtain ⟨ht₂,h₀⟩ := max_le_iff.mp ht
  have hp : 0 < t := by linarith
  have hn₂ : 2 ≤ n := by exact_mod_cast (ht₂.trans hn)
  have ha : (n:ℝ) ≤ 3 * (↑(n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
  have hq : (n:ℝ)/t ≤ ↑(n/2 : ℕ)/(t/3) := by
    rw [div_div_eq_mul_div,mul_comm (↑(n/2 : ℕ) : ℝ)]
    exact div_le_div_of_nonneg_right ha hp.le
  have hl := Real.log_le_log (by positivity : 0 < 1+(n:ℝ)/t) (add_le_add le_rfl hq)
  have hd : depth p n t ≤ depth p (n/2) (t/3) := by
    cases p with
    | one | finite => exact min_le_min le_rfl hl
    | infty => exact hl
  have H := hmain p (n/2) ε (t/3) hε (by linarith) (by linarith) (by linarith)
  apply (H.separate (n := n) (by omega)).mono
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [show c / 3 * t = c * (t/3) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.log_le_log (by linarith [(depth_properties p n hp).1]) (add_le_add le_rfl hd)

/-- Theorem 3. Every query is a truncated count over a different interval
and the guarantee holds for every LP lift chosen after the instance. -/
theorem theorem_three :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε : ℝ), 0 < ε →
        let t := min (n:ℝ) (1/ε)
        t₀ ≤ t → DistinctHard p n ε ((2:ℝ) ^ (c * t * logTwo (2 + beta p n t))) := by
  obtain ⟨c,t₀,hc,ht,hmain⟩ := matching_distinct
  refine ⟨c/4,t₀,by positivity,ht,?_⟩
  intro p n ε hε t hs
  have hn : t ≤ n := min_le_left ..
  have he : t * ε ≤ 1 := (le_div_iff₀ hε).mp (min_le_right ..)
  apply (hmain p n ε t hε.le hs hn he).mono
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ht' := ht.trans_le hs
  have hb := change_base p n ht' hn
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c / 4 * t)).trans_eq (by ring)

end
end IntervalSums.Lower
