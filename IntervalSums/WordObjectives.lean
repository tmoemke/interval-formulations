/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Lift
public import IntervalSums.Separation
public import IntervalSums.Weights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Linear objectives on words and on a projected formulation

The feasible distributions form a closed subset of a finite cube. Every
objective attains its maximum on a nonempty projection. On the true joint
hull, one accepted word attains the maximum. These facts specialize
separation to the exact objective inequality for the original word model.
-/
namespace IntervalSums
open Finset
noncomputable section
open Classical

namespace Lift
variable {X T E : Type} [Fintype X] (L : Lift X T)

theorem feasible_closed : IsClosed {p | L.Feasible p} := by
  have he : {p | L.Feasible p} =
      (⋂ x, {p : X → ℝ | 0 ≤ p x}) ∩ {p | ∑ x, p x = 1} ∩
        (⋂ t, {p | ∑ x, p x * L.row t x ≤ L.rhs t}) := by
    ext p
    simp only [Set.mem_setOf, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonneg,h.total⟩,h.bound⟩,
      fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  · exact isClosed_eq (continuous_finsetSum univ fun x _ => continuous_apply x) continuous_const
  · exact isClosed_iInter fun _ => isClosed_le
      (continuous_finsetSum univ fun x _ => (continuous_apply x).mul continuous_const)
      continuous_const

theorem feasible_compact : IsCompact {p | L.Feasible p} := by
  refine (isCompact_Icc (a := (0 : X → ℝ)) (b := 1)).of_isClosed_subset L.feasible_closed ?_
  intro p hp
  change L.Feasible p at hp
  exact ⟨hp.nonneg, fun x =>
    (single_le_sum (fun y _ => hp.nonneg y) (mem_univ x)).trans_eq hp.total⟩

theorem proj_compact [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) :
    IsCompact (L.proj f) := by
  change IsCompact ((fun p => mean p f) '' {p | L.Feasible p})
  exact L.feasible_compact.image (continuous_finsetSum univ fun x _ =>
    (continuous_apply x).smul continuous_const)

end Lift

namespace Mixed

section Coefficients
variable {J : Type} [Fintype J]

def dotMap (w : J → ℝ) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ j, w j • (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ)

theorem dotMap_apply (w v : J → ℝ) : dotMap w v = ∑ j, w j * v j := by
  simp [dotMap, sum_apply]

theorem dotMap_surjective : Function.Surjective (dotMap (J := J)) := by
  intro c
  refine ⟨fun j => c (Pi.single j 1), ?_⟩
  ext v
  rw [dotMap_apply]
  calc
    _ = ∑ j, c (Pi.single j (v j)) := by
      apply sum_congr rfl
      intro j _
      have h : (Pi.single j (v j) : J → ℝ) = v j • (Pi.single j 1 : J → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h, map_smul, smul_eq_mul, mul_comm]
    _ = c v := by rw [← map_sum, univ_sum_single]

end Coefficients

variable {n : ℕ} {A S I D : Type} [Fintype A] [Fintype D]
    (P : Instance n A S I D)

def letterMap (c : Fin n → A → ℝ) := dotMap (Function.uncurry c)

theorem letterMap_surjective :
    Function.Surjective (letterMap (n := n) (A := A)) := by
  intro F
  obtain ⟨f,rfl⟩ := dotMap_surjective F
  exact ⟨Function.curry f, rfl⟩

theorem letterMap_letters (c : Fin n → A → ℝ) (x : Word n A) :
    letterMap c (letters x) = ∑ i, c i (x i) := by
  rw [letterMap, dotMap_apply, Fintype.sum_prod_type]
  simp [letters, mul_ite, Function.uncurry]

theorem objective_features (c : Fin n → A → ℝ) (w : D → ℝ) (x : AcceptedWord P) :
    objective (letterMap c) w (features P x) = P.payoff c w x.1 := by
  simp only [objective, features, letterMap_letters, Instance.payoff, IntervalSums.objective]

def wordBest (c : Fin n → A → ℝ) (w : D → ℝ) :=
  sSup (Set.range (fun x : AcceptedWord P => P.payoff c w x.1))

omit [Fintype A] [Fintype D] in
theorem jointHull_nonempty (hne : Nonempty (AcceptedWord P)) : (jointHull P).Nonempty :=
  (Set.range_nonempty (features P)).mono (subset_convexHull ℝ _)

theorem jointHull_compact : IsCompact (jointHull P) := by
  rw [jointHull, ← Lift.simplex_proj]
  exact (Lift.simplex _).proj_compact _

theorem wordBest_greatest (hne : Nonempty (AcceptedWord P))
    (c : Fin n → A → ℝ) (w : D → ℝ) :
    IsGreatest (Set.range (fun x : AcceptedWord P => P.payoff c w x.1)) (wordBest P c w) := by
  let f := fun x : AcceptedWord P => P.payoff c w x.1
  have H : IsGreatest (Set.range f) (maxOf f) := by
    refine ⟨max_attained f, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact at_le_max f x
  change IsGreatest (Set.range f) (sSup (Set.range f))
  rw [H.csSup_eq]
  exact H

theorem support_jointHull (hne : Nonempty (AcceptedWord P))
    (c : Fin n → A → ℝ) (w : D → ℝ) :
    support (jointHull P) (letterMap c) w = wordBest P c w := by
  have H := wordBest_greatest P hne c w
  have he : IsGreatest (objective (letterMap c) w '' jointHull P) (wordBest P c w) := by
    constructor
    · obtain ⟨x,hx⟩ := H.1
      exact ⟨features P x,subset_convexHull ℝ _ (Set.mem_range_self x),
        (objective_features P c w x).trans hx⟩
    · rintro _ ⟨y,hy,rfl⟩
      let F := (letterMap c).coprod (dotMap w)
      have hs : Set.range (features P) ⊆ {z | F z ≤ wordBest P c w} := by
        rintro _ ⟨x,rfl⟩
        have hx := H.2 (Set.mem_range_self x)
        rw [← objective_features P c w x] at hx
        simpa only [F, ContinuousLinearMap.coprod_apply, dotMap_apply,
          Set.mem_setOf, objective] using hx
      have hF : Convex ℝ {z | F z ≤ wordBest P c w} :=
        convex_halfSpace_le F.toLinearMap.isLinear _
      have h : F y ≤ wordBest P c w := convexHull_min hs hF hy
      simpa only [F, ContinuousLinearMap.coprod_apply, dotMap_apply, objective] using h
  exact he.csSup_eq

variable [Fintype I] [Nonempty I] {μ : I → ℝ} {p : Exponent} {ε : ℝ}

/-- The two inclusions for the projected LP are equivalent to feasibility
and the objective guarantee against accepted words for every pair of signed
coefficient arrays. Both suprema are maxima by `support_greatest` and
`wordBest_greatest`. -/
theorem approx_iff_word_error {X T : Type} [Fintype X] (L : Lift X T)
    (f : X → ((Fin n × A) → ℝ) × (D → ℝ))
    (hne : Nonempty (AcceptedWord P)) (hμ : ∀ i, 0 < μ i) (hsum : ∑ i, μ i = 1)
    (hε : 0 ≤ ε) :
    Approx (fun d => (P.addr d).index) μ p ε (jointHull P) (L.proj f) ↔
      (L.proj f).Nonempty ∧ ∀ (c : Fin n → A → ℝ) (w : D → ℝ),
        |support (L.proj f) (letterMap c) w - wordBest P c w| ≤
          ε * dual (fun d => (P.addr d).index) μ p w := by
  have H := approx_iff_support_error (p := p) (query := fun d => (P.addr d).index)
    hμ hsum hε (jointHull_compact P) (jointHull_nonempty P hne)
    (convex_convexHull ℝ _) (L.proj_compact f)
  constructor
  · intro h
    obtain ⟨⟨e,v⟩,hv⟩ := jointHull_nonempty P hne
    obtain ⟨u,hu,_⟩ := h.1 e v hv
    have hQ : (L.proj f).Nonempty := ⟨(e,u),hu⟩
    refine ⟨hQ, fun c w => ?_⟩
    rw [abs_sub_comm, ← support_jointHull P hne]
    exact (H hQ (L.convex f)).mp h (letterMap c) w
  · rintro ⟨hQ,h⟩
    apply (H hQ (L.convex f)).mpr
    intro F w
    obtain ⟨c,rfl⟩ := letterMap_surjective F
    rw [support_jointHull P hne, abs_sub_comm]
    exact h c w

end Mixed
end
end IntervalSums
