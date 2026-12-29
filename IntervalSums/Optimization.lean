/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Geometry
public import IntervalSums.CheckedReduction
public import Mathlib.Data.Fintype.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Optimizing the rounded objective

The main result of this file proves the approximation step without a
hypothesis about the transition table. It compares all feasible pairs of
words and permitted rank assignments. The set is finite for a finite
alphabet. Enumerating this set is expensive. Efficient optimization over
it is a separate issue.
-/
namespace IntervalSums
namespace Optimization
open Finset
noncomputable section

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    [Fintype D] (w : D → ℝ) (c : Fin n → A → ℝ)

def estimate (L : Levels I H) (m : ℕ) (x : Word n A) (X : RankData n H) : ℝ :=
  objective c w x ((Geometry.layout P L X m).value P L m w true)

def penalized (L : Levels I H) (m : ℕ) (x : Word n A) (X : RankData n H) : ℝ :=
  estimate P w c L m x X - X.penalty P L w m

variable [Fintype I] {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))

/-- The witness tree need not be unique. Only its decoded ranks affect the objective. -/
def Feasible (x : Word n A) (X : RankData n U.H) : Prop :=
  P.Accepted x ∧ ∃ G, ∃ hp : Scale.permitted P U x G, X = Scale.decoded hp

variable {P U} {x : Word n A} {X : RankData n U.H}

/-- Every permitted solution satisfies the two-sided error bound. -/
theorem Feasible.sandwich (hf : Feasible P U x X) (hn : 0 < n)
    (hu : Scale.Certified P U) (m : ℕ) :
    |P.payoff c w x - estimate P w c (Scale.levels P U) m x X| ≤
      X.penalty P (Scale.levels P U) w m + (3 * ε / 16 + 57600 / 2^m) * mass w := by
  obtain ⟨_, G, hp, rfl⟩ := hf
  exact Rounding.Layout.sandwich (Geometry.layout_correct P (Scale.levels P U)
    (Scale.decoded hp) m) w hn c x ε
    (fun d => (hu.sound x G hp d).trans (by linarith))

omit [Fintype D] in
theorem feasible_ranks (hu : Scale.Certified P U) (hx : P.Accepted x) :
    ∃ R, Feasible P U x R := by
  obtain ⟨G, hp, _⟩ := hu.exact x 0 (by positivity)
  exact ⟨_, hx, G, hp, rfl⟩

/-- Every maximum of the penalized objective has the desired guarantee,
including for zero total score weight. -/
theorem Feasible.approximation (hf : Feasible P U x X) (hn : 0 < n)
    (he : 0 < ε) (hu : Scale.Certified P U) {m : ℕ}
    (hm : (2:ℝ)^19 ≤ 2^m * ε)
    (best : ∀ y Y, Feasible P U y Y →
      penalized P w c (Scale.levels P U) m y Y ≤ penalized P w c (Scale.levels P U) m x X)
    (y : Word n A) (hy : P.Accepted y) :
    P.payoff c w y - ε * mass w ≤ P.payoff c w x := by
  obtain ⟨G, hp, good⟩ := hu.good_tree P U y w m
  have fy : Feasible P U y (Scale.decoded hp) := ⟨hy, G, hp, rfl⟩
  exact penalized_comparison (mass_nonneg w) he hm (hf.sandwich w c hn hu m)
    (fy.sandwich w c hn hu m) good (best _ _ fy)

/-- An explicit choice of starting resolution for the DP theorem. -/
def exponent (ε : ℝ) : ℕ := Nat.clog 2 ⌈2^19 / ε⌉₊

theorem resolution_bound (he : 0 < ε) : (2:ℝ)^19 ≤ 2^exponent ε * ε := by
  rw [← div_le_iff₀ he]
  exact (Nat.le_ceil _).trans (by
    have h := Nat.le_pow_clog (by decide : 1 < 2) ⌈(2:ℝ)^(19:ℕ) / ε⌉₊
    unfold exponent
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using Nat.cast_le (α := ℝ) |>.mpr h)

theorem resolution_size (he : 0 < ε) (he' : ε ≤ 1) :
    (2:ℝ)^exponent ε < 2^20 / ε := by
  have hm : 0 < exponent ε := by
    apply Nat.clog_pos (by decide)
    rw [Nat.lt_ceil, Nat.cast_one, lt_div_iff₀ he]
    linarith
  have h : (2:ℕ)^(exponent ε - 1) < ⌈2^19 / ε⌉₊ :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hm (by decide))
  rw [Nat.lt_ceil, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [show exponent ε = exponent ε - 1 + 1 from (Nat.sub_add_cancel hm).symm, pow_succ]
  rw [lt_div_iff₀ he] at h ⊢
  linarith

/-- The comparison class is finite even though the contributions are real. -/
def rankFintype (n H : ℕ) : Fintype (RankData n H) := by
  let code (r : RankData n H) : Fin (n+1) → Fin (2^(H+1)) :=
    fun t => ⟨r.r t, r.bound t⟩
  apply Fintype.ofInjective code
  rintro ⟨r, hr, h⟩ ⟨s, hs, h'⟩ e
  have he : r = s := funext fun t => congrArg Fin.val (congrFun e t)
  subst s
  rfl

/-- One change of units works for every signed objective. We prove that a
maximum exists and that every maximizing witness is good. No bound on the
size of the search space is asserted here. -/
theorem rounded_optimization [Fintype A] [Nonempty I] (hn : 0 < n) (he : 0 < ε)
    (he' : ε ≤ 1) (feasible : ∃ x, P.Accepted x) :
    ∃ U : Scale.Reduction n (Scale.scales P) (ε/2), Scale.Certified P U ∧
      ∀ (w : D → ℝ) (c : Fin n → A → ℝ),
      let f := penalized P w c (Scale.levels P U) (exponent ε)
      ∃ x X, Feasible P U x X ∧
        (∀ y Y, Feasible P U y Y → f y Y ≤ f x X) ∧
        (∀ y, P.Accepted y → P.payoff c w y - ε * mass w ≤ P.payoff c w x) := by
  classical
  obtain ⟨U, hu⟩ := Scale.checked_reduction P hn (by positivity : 0 < ε/2) (by linarith)
  refine ⟨U, hu, ?_⟩
  intro w c f
  letI := rankFintype n U.H
  let pairs := univ.filter (fun z : Word n A × RankData n U.H => Feasible P U z.1 z.2)
  obtain ⟨x₀, hx⟩ := feasible
  obtain ⟨R₀, hR⟩ := feasible_ranks hu hx
  have ne : pairs.Nonempty := ⟨(x₀, R₀), mem_filter.mpr ⟨mem_univ _, hR⟩⟩
  obtain ⟨⟨x, X⟩, hmem, hb⟩ := exists_max_image pairs (fun z => f z.1 z.2) ne
  have hf : Feasible P U x X := (mem_filter.mp hmem).2
  have best : ∀ y Y, Feasible P U y Y → f y Y ≤ f x X :=
    fun y Y h => hb (y,Y) (mem_filter.mpr ⟨mem_univ _, h⟩)
  exact ⟨x, X, hf, best, hf.approximation w c hn he hu (resolution_bound he) best⟩

end
end Optimization
end IntervalSums
