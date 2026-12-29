/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLongest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact rational rewards for the signed counter algorithm

There is no need to guess a common denominator. The recurrence compares
rational totals directly, including negative values. Once given the
tables, it needs only the base graph tests, increments and rational data.
-/

namespace IntervalSums.CutGraph
open CutPaths CutLocal CutVector Mixed

variable {V G Y C I D A : Type} {n h l B N : ℕ}

namespace Rational

/-- All data required to price a transition. A score oracle is evaluated
only at a clipped rational vector. -/
structure Input (G C I D : Type) (n : ℕ) where
  query : D → I
  cut : D → ℕ
  a : I → ℕ
  b : I → ℕ
  lev : C → I → ℕ
  resolution : ℕ
  scale : C → I → ℚ
  w : D → ℚ
  orig : Fin (n+1) → G → ℚ
  score : D → G → (C × Bool → ℚ) → ℚ

variable (R : Input G C I D n)

def coordinates (T : Tables C I) (j : ℕ) (v : State C N B) (d : D) (u : C × Bool) : ℚ :=
  let i := R.query d
  let z := entry T j v u.1
  let count := if u.2 then z.2 i else z.1 i
  min 1 (max 0 (((2^(R.lev u.1 i - R.resolution) * count : ℕ) : ℚ) / R.scale u.1 i))

def estimate (T : Tables C I) (j : ℕ) (g : G) (v : State C N B) (d : D) :=
  if j = R.cut d then R.score d g (coordinates R T j v d) else 0

def tests [Fintype C] (T : Tables C I) (j : ℕ) (u v : State C N B) (i : I) :=
  ∑ c, localTests (R.a i) (R.b i) (2^min (R.lev c i) R.resolution) j
    ((u c).1.val / 2^(R.lev c i-R.resolution)) ((v c).1.val / 2^(R.lev c i-R.resolution))
    ((entry T (j-1) u c).1 i) ((entry T (j-1) u c).2 i)
    ((entry T j v c).1 i) ((entry T j v c).2 i)

variable [Fintype C] [Fintype I] [DecidableEq I] [Fintype D]

def weight (i : I) := ∑ d, if R.query d = i then |R.w d| else 0

def reward (T : Tables C I) (j : Fin (n+1)) (e : Edge G C N B) : ℚ :=
  R.orig j e.1 + (∑ d, R.w d * estimate R T j.val e.1 e.2.2 d) -
    ∑ i, weight R i * tests R T j.val e.2.1 e.2.2 i

variable (M : CutFormulation.Instance Y C I D A n h l) (label : D → G → A)

structure Represents : Prop where
  query : R.query = M.query
  cut : R.cut = M.cut
  left : R.a = M.a
  right : R.b = M.b
  levels : R.lev = M.lev
  res : R.resolution = l
  scale : ∀ c i, (R.scale c i : ℝ) = M.scale c i
  score : ∀ d g (v : C × Bool → ℚ), (∀ u, v u ∈ Set.Icc (0:ℚ) 1) →
    (R.score d g v : ℝ) = M.score d (label d g) (fun u => v u)

omit [Fintype C] [Fintype I] [Fintype D] [DecidableEq I] in
theorem estimate_eq (hr : Represents R M label) (T : Tables C I) (j : ℕ)
    (g : G) (v : State C N B) (d : D) :
    (estimate R T j g v d : ℝ) = scoreAt M T label j g v d := by
  have hc : ∀ u, coordinates R T j v d u ∈ Set.Icc (0:ℚ) 1 :=
    fun _ => ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  rw [estimate, scoreAt, hr.cut]
  split
  · rw [hr.score _ _ _ hc]
    apply congrArg (M.score d (label d g))
    funext u
    simp only [coordinates, CutRead.estimate, clip, hr.query, hr.levels, hr.res,
      Rat.cast_min, Rat.cast_max, Rat.cast_zero, Rat.cast_one, Rat.cast_div,
      Rat.cast_natCast, hr.scale]
  · simp

theorem reward_eq (hr : Represents R M label) (T : Tables C I) (j : Fin (n+1))
    (e : Edge G C (M.g n) B) :
    (reward R T j e : ℝ) = Base.reward M T label (fun d => R.w d)
      (fun i a => R.orig i a) j e := by
  have hw (i) : (weight R i : ℝ) = alpha M.query (fun d => (R.w d : ℝ)) i := by
    rw [weight, alpha, Rat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hr.query]
    by_cases h : M.query d = i <;> simp [h]
  simp only [reward, Base.reward, value, price, Rat.cast_sub, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_natCast, estimate_eq R M label hr, hw]
  simp only [tests, failuresAt, hr.left, hr.right, hr.levels, hr.res]

/-- An executable rational recurrence. The enumeration is over edges and
endpoint states, never over complete paths. -/
def run [DecidableEq V] [DecidableEq C] (src dst : G → V)
    (inc : Fin n → G → C → ℕ) (N B : ℕ) (cs : List C) (gs : List G)
    (check : Fin (n+1) → G → Bool) (T : Tables C I) :
    Option (Fin (n+1) → Edge G C N B) :=
  Longest.run (fun e => (src e.1,e.2.1)) (fun e => (dst e.1,e.2.2))
    (Enumeration.edges N B cs gs)
    (fun j e => check j e.1 && Fin.cases
      (decide (e.2.1 = e.2.2 ∧ ∀ c, (e.2.2 c).1.val = 0))
      (fun i => decide (∀ c, (e.2.2 c).1.val = (e.2.1 c).1.val + inc i e.1 c)) j)
    (reward R T)

variable {M} (P : Base M V G) [DecidableEq V] [DecidableEq C]

/-- Any fixed tables admitting the signed guarantee can be used by the
rational recurrence. The number of bits is arbitrary. -/
theorem signed_of_best [Nonempty Y] [Nonempty C] [Nonempty I]
    (hr : Represents R M label) (harc : ReadsArc M P.arc label)
    {ε : ℝ} (T : Tables C I)
    (hbest : ∀ (cost : Y → ℝ) (x : Expanded Y C n B),
      (∀ z : Expanded Y C n B, M.penalized T cost (fun d => R.w d) z ≤
        M.penalized T cost (fun d => R.w d) x) →
      ∀ y, value (fun d => R.w d) (cost y) (M.actual y) - ε * mass (fun d => R.w d) ≤
        value (fun d => R.w d) (cost x.1) (M.actual x.1)) :
    let w := fun d => (R.w d : ℝ)
    let cost := fun y => ∑ j, (R.orig j (P.arc y j) : ℝ)
    ∀ (cs : List C) (gs : List G), (∀ c, c ∈ cs) → (∀ g, g ∈ gs) →
      ∀ check, P.graph.Checks check → ∃ x : Expanded Y C n B,
        run R P.graph.src P.graph.dst P.inc (M.g n) B cs gs check T =
          some (transition M P.arc x) ∧
        ∀ y, value w (cost y) (M.actual y) - ε * mass w ≤
          value w (cost x.1) (M.actual x.1) := by
  classical
  intro w cost cs gs hcs hgs check hc
  let F := P.expand B
  have he : P.checkExpansion B check = F.permit := by
    funext j e
    exact Bool.eq_iff_iff.mpr ((P.checkExpansion_spec B hc j e).trans
      (by rw [Layered.permit, decide_eq_true_iff]))
  obtain ⟨y⟩ := ‹Nonempty Y›
  let x₀ : Expanded Y C n B := (y,fun _ _ => ⟨0,by positivity⟩)
  obtain ⟨q,hq,hlegal,hmax⟩ := F.longest_of_legal _
    (Enumeration.edges_complete _ _ hcs hgs) (reward R T) (P.legal_transition x₀)
  obtain ⟨x,rfl⟩ := (P.legal_iff B q).mp hlegal
  refine ⟨x,?_,hbest cost x (fun z => ?_)⟩
  · change Longest.run F.src F.dst (Enumeration.edges (M.g n) B cs gs)
      (P.checkExpansion B check) (reward R T) = _
    rw [he]
    exact hq
  · have hh := Rat.cast_le (K := ℝ) |>.mpr (hmax _ (P.legal_transition z))
    simp only [Rat.cast_sum, reward_eq R M label hr] at hh
    let f := fun j g => (R.orig j g : ℝ)
    rw [P.reward_sum T label harc w cost f (fun _ => rfl) z,
      P.reward_sum T label harc w cost f (fun _ => rfl) x]
    exact hh

theorem signed [Nonempty Y] [Nonempty C] [Nonempty I]
    (hr : Represents R M label) (harc : ReadsArc M P.arc label)
    {ε : ℝ} (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ ε / 4) :
    let B := bits (Fintype.card I) (Fintype.card C) h l (ε / 4)
    let w := fun d => (R.w d : ℝ)
    let cost := fun y => ∑ j, (R.orig j (P.arc y j) : ℝ)
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ (cs : List C) (gs : List G), (∀ c, c ∈ cs) → (∀ g, g ∈ gs) →
        ∀ check, P.graph.Checks check → ∃ x : Expanded Y C n B,
          run R P.graph.src P.graph.dst P.inc (M.g n) B cs gs check T =
            some (transition M P.arc x) ∧
          ∀ y, value w (cost y) (M.actual y) - ε * mass w ≤
            value w (cost x.1) (M.actual x.1) := by
  intro B w cost
  obtain ⟨T,ht,hbest⟩ := M.signed w hε hl
  exact ⟨T,ht,signed_of_best R label P hr harc T hbest⟩

end Rational
end IntervalSums.CutGraph
