/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerInstance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reduction from normalized LP approximation to nonnegative rank

For the padded unrestricted binary instance, its exact letter
coordinates imply a lower bound of `n` inequalities. Together with
the error transfer this gives an explicit multiplicative reduction
from any nonnegative rank bound for the threshold matrix.
-/

namespace IntervalSums.Lower
open Finset Mixed
noncomputable section

variable {V I X : Type} [Add V] [SMul ℝ V]

namespace Formulation

variable [Add X] [SMul ℝ X] (L : Formulation V I X)

def pattern (x : V) (i : I) := decide (L.slack i x = 0)

/-- Feasible points with the same set of tight inequalities have the
same vanishing affine functionals among all valid inequalities. -/
theorem zero_transfer [Fintype I] {g : V → ℝ} (hg : Preserves g)
    (h : ∀ x ∈ L.feasible, 0 ≤ g x) {x y : V} (hx : x ∈ L.feasible) (hy : y ∈ L.feasible)
    (he : L.pattern x = L.pattern y) (hx0 : g x = 0) : g y = 0 := by
  obtain ⟨c,u,hc,hu,hc'⟩ := L.decompose ⟨x,hx⟩ hg h
  have hn (i) (_ : i ∈ univ) := mul_nonneg (hu i) (hx.2 i)
  have heq := hc' x hx
  have hsum := sum_nonneg hn
  have cz : c = 0 := by linarith
  rw [hc' y hy, cz, zero_add]
  refine sum_eq_zero fun i hi => ?_
  have hi' := single_le_sum hn hi
  have hp : u i * L.slack i x = 0 := by linarith [hn i hi]
  rcases mul_eq_zero.mp hp with hi0|hi0
  · rw [hi0,zero_mul]
  have hi' := congrFun he i
  simp [pattern, hi0] at hi'
  rw [hi',mul_zero]

end Formulation

variable {n m M A : ℕ} {ε : ℝ} {p : Exponent}

theorem letters_nonneg {S J D : Type} {P : Instance n Bool S J D}
    {z : Indicators n × (D → ℝ)} (hz : z ∈ jointHull P) (i : Fin n) (b : Bool) :
    0 ≤ z.1 (i,b) := by
  let T : Set (Indicators n × (D → ℝ)) := {x | 0 ≤ x.1 (i,b)}
  have sub : Set.range (features P) ⊆ T := by
    rintro _ ⟨w,rfl⟩
    change 0 ≤ letters w.val (i,b)
    unfold letters
    split <;> simp
  have hc : Convex ℝ T := by
    intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min sub hc hz

/-- The pattern of tight inequalities determines the complete word. -/
theorem cube_size [Fintype I] {S J D : Type} [Fintype J] [Nonempty J] [Fintype D]
    (P : Instance n Bool S J D) (hall : ∀ w, P.Accepted w)
    (L : Formulation V I (Indicators n × (D → ℝ))) {q : D → J} {μ : J → ℝ}
    (ha : Approx q μ p ε (jointHull P) L.image) : n ≤ Fintype.card I := by
  classical
  have hc (w : Word n Bool) : ∃ v ∈ L.feasible, (L.report v).1 = letters w := by
    have hm : (letters w,P.value w) ∈ jointHull P :=
      subset_convexHull ℝ _ ⟨⟨w,hall w⟩,rfl⟩
    obtain ⟨_,⟨v,hv,he⟩,_⟩ := ha.1 _ _ hm
    exact ⟨v,hv,congrArg Prod.fst he⟩
  choose v hv he using hc
  have inj : Function.Injective (fun w => L.pattern (v w)) := by
    intro x y heq
    funext j
    by_contra hne
    let g (u : V) := (L.report u).1 (j,y j)
    have hg : Preserves g := by
      intro u u' a b h
      unfold g
      rw [L.proj _ _ a b h]
      rfl
    have valid (u) (hu : u ∈ L.feasible) : 0 ≤ g u := by
      obtain ⟨_,hz,_⟩ := ha.2 (L.report u).1 (L.report u).2 ⟨u,hu,rfl⟩
      exact letters_nonneg hz _ _
    have hz : g (v x) = 0 := by simp [g,he,letters,hne]
    have hz' := L.zero_transfer hg valid (hv x) (hv y) heq hz
    simp [g,he,letters] at hz'
  have hb := Fintype.card_le_of_injective _ inj
  simpa [Word, Fintype.card_fun, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using hb

def project (hn : m*A ≤ n) (L : Formulation V I (Output n m M A)) :
    Formulation V I (Point m M A) where
  equations := L.equations
  domain := L.domain
  slack := L.slack
  affine := L.affine
  report := fun v => restrictMap M hn (L.report v)
  proj := by
    intro x y a b h
    rw [L.proj _ _ a b h, map_add, map_smul, map_smul]

theorem project_image (hn : m*A ≤ n) (L : Formulation V I (Output n m M A)) :
    (project hn L).image = restrictMap M hn '' L.image := by
  rw [Formulation.image, Formulation.image, Set.image_image]
  rfl

variable [Nonempty (Count m M A)]

theorem project_covers (hn : m*A ≤ n) {P K : Set (Output n m M A)}
    (h : Covers id (uniform (Count m M A)) p ε P K) :
    Covers id (uniform (Count m M A)) p ε (restrictMap M hn '' P) (restrictMap M hn '' K) := by
  rintro x C ⟨⟨y,C'⟩,hy,he⟩
  change (read hn y,C') = (x,C) at he
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  obtain ⟨u,hu,hv⟩ := h y C' hy
  exact ⟨u,⟨(y,u),hu,rfl⟩,hv⟩

variable [Fintype I]

/-- Concrete reduction to `s+3D+3` nonnegative terms for the exact
threshold matrix. No feasibility or boundedness of the lifting
variables is assumed beyond the two approximation inclusions. -/
theorem padded_factor {E : System m M} (hE : Sound E) (hA : 2 ≤ A) (hn : m*A ≤ n)
    (hm : m ≤ 36*M) (hp : 0 < m + 6*M)
    (L : Formulation V I (Output n m M A))
    (hb : 288 * allowance (Fintype.card (Count m M A)) (m + 6*M) p ε ≤ 1 / 8)
    (ha : Approx id (uniform (Count m M A)) p ε
      (jointHull (padded E (by omega) hn)) L.image) :
    n ≤ Fintype.card I ∧ Nonempty (Factors (Terms m M A I) (matrix (A := A) E)) := by
  refine ⟨cube_size _ (all_accepted E _ hn) L ha, ?_⟩
  apply factor_of_approx hE hA hm hp (project hn L) hb
  rw [project_image, ← projected_hull E (by omega) hn]
  exact ⟨project_covers hn ha.1, project_covers hn ha.2⟩

omit [Nonempty (Count m M A)] in
theorem allowance_le (m M A : ℕ) (hA : 2 ≤ A) (hp : 0 < m + 6*M)
    (p : Exponent) (hε : 0 ≤ ε) :
    allowance (Fintype.card (Count m M A)) (m + 6*M) p ε ≤
      ((m + 6*M : ℕ) : ℝ) * ε * (A:ℝ) ^ (2 * power p) := by
  have hd : Fintype.card (Count m M A) ≤ (m + 6*M)*A^2 := by
    rw [card_count, Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ..) _))
  have hr : (0:ℝ) < ((m + 6*M : ℕ) : ℝ) := by positivity
  have hr' : (Fintype.card (Count m M A) : ℝ) / ((m + 6*M : ℕ) : ℝ) ≤ (A:ℝ)^2 := by
    rw [div_le_iff₀ hr, mul_comm]
    exact_mod_cast hd
  have he : 0 ≤ power p := by
    cases p with
    | one => exact zero_le_one
    | infty => exact le_rfl
    | finite p hp => exact div_nonneg zero_le_one (zero_le_one.trans hp.le)
  unfold allowance
  rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr' he) (by positivity)

/-- Lower bound expressed without choosing a minimizing factorization. -/
def RankAtLeast {U W : Type} (F : U → W → ℝ) (r : ℝ) : Prop :=
  ∀ (T : Type) [Fintype T], Factors T F → r ≤ Fintype.card T

/-- Every nonnegative rank lower bound for the threshold matrix
passes to every approximate lift, up to a factor of seven. -/
theorem padded_lower {E : System m M} (hE : Sound E) (hA : 2 ≤ A) (hn : m*A ≤ n)
    (hm : m ≤ 36*M) (hp : 0 < m + 6*M) (hD : Fintype.card (Count m M A) ≤ n)
    (L : Formulation V I (Output n m M A)) (hε : 0 ≤ ε)
    (hb : 288 * (((m + 6*M : ℕ) : ℝ) * ε * (A:ℝ) ^ (2 * power p)) ≤ 1 / 8)
    (ha : Approx id (uniform (Count m M A)) p ε
      (jointHull (padded E (by omega) hn)) L.image)
    {r : ℝ} (hr : RankAtLeast (matrix (A := A) E) r) :
    n ≤ Fintype.card I ∧ r ≤ 7 * Fintype.card I := by
  have hb' := (mul_le_mul_of_nonneg_left (allowance_le m M A hA hp p hε)
    (by norm_num : (0:ℝ) ≤ 288)).trans hb
  obtain ⟨hs,⟨F⟩⟩ := padded_factor hE hA hn hm hp L hb' ha
  have hd := Fintype.card_pos (α := Count m M A)
  refine ⟨hs,(hr _ F).trans ?_⟩
  rw [card_terms]
  exact_mod_cast (show Fintype.card I + 3 * Fintype.card (Count m M A) + 3 ≤
    7 * Fintype.card I by omega)

end
end IntervalSums.Lower
