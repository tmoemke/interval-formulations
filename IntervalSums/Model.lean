/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Words, queries and signed objectives

Positions are indexed from zero. Cut `t` follows exactly `t` positions.
A transition at position `i` runs from layer `i` to layer `i+1`. Both
automaton states and letters can be tagged by layer. This accommodates
different alphabets at different positions, including one letter per arc.

The functions used as scores have an arbitrary extension to the real plane.
Only their restriction to the unit square is constrained.
-/

namespace IntervalSums

noncomputable section

def clip (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem clip_eq_one {x : ℝ} (h : 1 ≤ x) : clip x = 1 :=
  min_eq_left (h.trans (le_max_right ..))

theorem clip_mono : Monotone clip :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem clip_dist (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  have aux (a b : ℝ) (h : a ≤ b) : clip b - clip a ≤ b - a := by
    unfold clip
    rcases le_total b 0 with hb | hb
    · rw [max_eq_left hb, max_eq_left (h.trans hb)]
      linarith
    rw [max_eq_right hb]
    have h' : max 0 a ≤ b := max_le hb h
    rcases le_total 1 (max 0 a) with ha | ha
    · rw [min_eq_left ha, min_eq_left (ha.trans h')]
      linarith
    rw [min_eq_right ha]
    linarith [min_le_right (1 : ℝ) b, le_max_right (0 : ℝ) a]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (clip_mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux x y h
  · rw [abs_of_nonneg (sub_nonneg.mpr (clip_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux y x h

/-- A clipped difference, with the smaller rank first. -/
def answer (s a b : ℝ) : ℝ := clip ((b - a) / s)

theorem answer_shift (s a b c : ℝ) : answer s (a+c) (b+c) = answer s a b := by
  simp [answer]

theorem answer_saturated {s a b : ℝ} (hs : 0 < s) (h : a + s ≤ b) :
    answer s a b = 1 :=
  clip_eq_one ((le_div_iff₀ hs).mpr (by linarith))

theorem answer_dist {s a b a' b' δ : ℝ} (hs : 0 < s)
    (ha : |a - a'| ≤ δ) (hb : |b - b'| ≤ δ) :
    |answer s a b - answer s a' b'| ≤ (2 * δ) / s := by
  apply (clip_dist _ _).trans
  rw [← sub_div, abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

structure Score where
  eval : ℝ → ℝ → ℝ
  lip : ∀ {u v u' v' : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
    u' ∈ Set.Icc (0 : ℝ) 1 → v' ∈ Set.Icc (0 : ℝ) 1 →
    |eval u v - eval u' v'| ≤ max |u - u'| |v - v'|

structure Query (n : ℕ) where
  a : Fin (n+1)
  b : Fin (n+1)
  lt : a < b
  scale : ℝ
  pos : 0 < scale

/-- A query may have many addresses, with repeated cuts and different scores. -/
structure Address {n : ℕ} (I : Type) (query : I → Query n) where
  index : I
  cut : Fin (n+1)
  left : (query index).a ≤ cut
  right : cut ≤ (query index).b
  score : Score

/-- A transition predicate can disallow any letter at any layer. -/
structure Instance (n : ℕ) (A S I D : Type) where
  initial : S → Prop
  final : S → Prop
  transition : Fin n → S → A → S → Prop
  contribution : Fin n → A → ℝ
  nonneg : ∀ i a, 0 ≤ contribution i a
  query : I → Query n
  addr : D → Address I query

abbrev Word (n : ℕ) (A : Type) := Fin n → A

namespace Instance

variable {n : ℕ} {A S I D : Type} (P : Instance n A S I D)

def Accepted (x : Word n A) : Prop :=
  ∃ path : Fin (n+1) → S, P.initial (path 0) ∧ P.final (path (Fin.last n)) ∧
    ∀ i, P.transition i (path i.castSucc) (x i) (path i.succ)

def rank (x : Word n A) (t : Fin (n+1)) : ℝ :=
  ∑ i : Fin n, if i.val < t.val then P.contribution i (x i) else 0

@[simp] theorem rank_zero (x : Word n A) : P.rank x 0 = 0 := by simp [rank]

theorem rank_mono (x : Word n A) : Monotone (P.rank x) := by
  intro t u h
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < t.val
  · simp [hi, lt_of_lt_of_le hi (show t.val ≤ u.val from h)]
  · simp only [if_neg hi]
    split <;> simp [P.nonneg]

def atRanks (r : Fin (n+1) → ℝ) (d : D) : ℝ :=
  let z := P.addr d
  let i := P.query z.index
  z.score.eval (answer i.scale (r i.a) (r z.cut)) (answer i.scale (r z.cut) (r i.b))

theorem atRanks_shift (r : Fin (n+1) → ℝ) (c : ℝ) (d : D) :
    P.atRanks (fun i => r i + c) d = P.atRanks r d := by
  simp [atRanks, answer_shift]

def value (x : Word n A) : D → ℝ := P.atRanks (P.rank x)

end Instance

variable {n : ℕ} {A S I D : Type} [Fintype D]

/-- The linear term can in particular specify an arbitrary cost per arc. -/
def objective (c : Fin n → A → ℝ) (w : D → ℝ) (x : Word n A) (v : D → ℝ) : ℝ :=
  (∑ i, c i (x i)) + ∑ d, w d * v d

def mass (w : D → ℝ) : ℝ := ∑ d, |w d|

theorem mass_nonneg (w : D → ℝ) : 0 ≤ mass w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

def Instance.payoff (P : Instance n A S I D) (c : Fin n → A → ℝ)
    (w : D → ℝ) (x : Word n A) : ℝ :=
  objective c w x (P.value x)

theorem objective_dist (c : Fin n → A → ℝ) (w : D → ℝ) (x : Word n A) (v u : D → ℝ) :
    |objective c w x v - objective c w x u| ≤ ∑ d, |w d| * |v d - u d| := by
  rw [objective, objective, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← abs_mul]
  exact Finset.abs_sum_le_sum_abs _ _

end
end IntervalSums
