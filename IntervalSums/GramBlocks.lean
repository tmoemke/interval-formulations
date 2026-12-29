/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTurns
public import IntervalSums.CanonicalOccurrence
public import IntervalSums.StateOnce

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading occupied blocks with two states

A single additive test returns an arbitrary function of the two
physical endpoints and the turn suffix at a specified cut and height.
The endpoints are available directly on the contributing tuple.
-/
namespace IntervalSums.Flow.TreeGram.Automaton

open Decorated

private theorem eq_on_tree {T : Type} [DecidableEq T] (x : Tree T) (f g : T → ℝ)
    (h : ∀ t, 0 < x.count t → f t = g t) : x.total f = x.total g := by
  induction x with
  | leaf t => exact h t (Tree.count_leaf_pos.mpr rfl)
  | unary t y ih =>
    rw [Tree.total,Tree.total,h t (Tree.count_unary_pos.mpr (Or.inl rfl)),
      ih (fun v hv => h v (Tree.count_unary_pos.mpr (.inr hv)))]
  | split t y z ih jh =>
    rw [Tree.total,Tree.total,h t (Tree.count_split_pos.mpr (Or.inl rfl)),
      ih (fun v hv => h v (Tree.count_split_pos.mpr (.inr (.inl hv)))),
      jh (fun v hv => h v (Tree.count_split_pos.mpr (.inr (.inr hv))))]

variable {n H D K k : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    (turn : B → Fin (2^k)) (t : Fin (n+1)) (h : ℕ) (g : ℕ → ℕ → Fin (2^K) → ℚ)


def endpointPrice (v : Decor P X δ H D W) : ℚ :=
  priceAt turn t h (g v.val.1.val.1.lo.val v.val.1.val.1.hi.val) v

def blockAt : Automaton (Decor P X δ H D W) Bool := additive (endpointPrice turn t h g)

variable {x : Tree (Decor P X δ H D W)} (hx : (grammar P X δ H D W).Accepted x)
    {R : RankData n H} (hr : ∀ i, TurnRead.rank x i = R.r i)
    (hw : TurnRead.Carries W turn) (hk : K ≤ k) (hh : h ≤ H+1)
include hx hr hw hk hh

theorem blockAt_value :
    (blockAt turn t h g).value x =
      let j := R.index h t
      let F := R.block h j
      g F.lo F.hi (Turns.memory K j) := by
  classical
  let F := R.block h (R.index h t)
  have he := readAt_value turn t h (g F.lo F.hi) hw hk hh hx
  rw [hr] at he
  refine Eq.trans ?_ he
  apply Rat.cast_injective (α := ℝ)
  rw [blockAt,readAt,additive_total,additive_total]
  refine eq_on_tree x _ _ fun v hv => ?_
  have h₀ : (g v.val.1.val.1.lo.val v.val.1.val.1.hi.val) = g (src v).1.lo.val (src v).1.hi.val := rfl
  simp only [endpointPrice,h₀,priceAt_eq,observe]
  cases hb : v.val.2.1 with
  | none => rfl
  | some b =>
    simp only [TurnRead.localRead]
    split
    · rename_i htest

      obtain ⟨T,j,hc,ho,_⟩ := canonical_occurrence (R := R) hx hr hv (by change v.val.2.1 ≠ none; simp [hb])
      obtain ⟨hl,hu⟩ := hc.endpoints (hc.occupied.mpr ho)
      have hi := (hc.fibre t).mpr htest.2
      have hh' : (src v).1.level.val = h := htest.1
      rw [hh'] at hi hl hu
      rw [← hi] at hl hu
      change F.lo = _ at hl
      change F.hi + 1 = _ at hu
      rw [← hl,← Nat.succ.inj hu]
    · rfl

theorem sameAt_value (u : Fin (n+1)) :
    (blockAt turn t h (fun l r (_ : Fin (2^K)) => if l ≤ u.val ∧ u.val ≤ r then 1 else 0)).value x =
      if R.index h u = R.index h t then 1 else 0 := by
  rw [blockAt_value turn t h _ hx hr hw hk hh]
  simp only [R.mem_block (R.index_mem h t)]

end IntervalSums.Flow.TreeGram.Automaton
