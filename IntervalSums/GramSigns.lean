/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafBits
public import IntervalSums.GramTestOps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed unit weights on tree automata

A rational number with denominator one and numerator bounded by one
is a sign or zero. Tensor products of these weights preserve the bound.
Only the final scale of an output test needs the price denominator.
-/
namespace IntervalSums.Flow.TreeGram

variable {d b : ℕ} {x y : ℚ}

theorem Bound.sign_mul (h : Bound d 1 b x) (g : Bound 1 1 1 y) : Bound d 1 b (x*y) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := g
  refine ⟨u*v,by simp [div_mul_eq_mul_div],?_⟩
  rw [Int.natAbs_mul]
  simpa using Nat.mul_le_mul hu hv

theorem Bound.minusOne : Bound 1 1 1 (-1) := ⟨-1,by norm_num,le_rfl⟩

theorem Bound.bit_sub (hx : Bit x) (hy : Bit y) : Bound 1 1 1 (x-y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [sub_zero,zero_sub,sub_self] <;> first | exact Bound.zero | exact Bound.minusOne |
      exact Bound.unit (by decide) le_rfl

namespace Weights

variable {T Q R J : Type} {A : Automaton T Q} {B : Automaton T R}

theorem sign_scale (h : Weights A 1 1) (hd : 0 < d) (hb : d ≤ b)
    (hx : Bound d 1 b x) : Weights (A.scale x) d b := by
  have ha {v : ℚ} (hv : Bound 1 1 1 v) : Bound d 1 b v := by
    simpa using (Bound.unit hd hb).sign_mul hv
  exact ⟨fun _ _ => ha (h.leaf ..),fun _ _ _ => ha (h.unary ..),
    fun _ _ _ _ => ha (h.split ..),fun _ => hx.sign_mul (h.final _)⟩

theorem sign_tensor (h : Weights A 1 1) (g : Weights B 1 1) :
    Weights (A.tensor B) 1 1 :=
  ⟨fun _ _ => (h.leaf ..).sign_mul (g.leaf ..),
    fun _ _ _ => (h.unary ..).sign_mul (g.unary ..),
    fun _ _ _ _ => (h.split ..).sign_mul (g.split ..),
    fun _ => (h.final _).sign_mul (g.final _)⟩

theorem join_add (h : Weights A d b) (g : Weights B d b) :
    Weights (A.plus B) d b := by
  constructor
  · intro t i; cases i <;> first | exact h.leaf .. | exact g.leaf ..
  · intro t i j; cases i <;> cases j <;> first | exact Bound.zero | exact h.unary .. | exact g.unary ..
  · intro t i j k
    cases i <;> cases j <;> cases k <;> first | exact Bound.zero | exact h.split .. | exact g.split ..
  intro i; cases i <;> first | exact h.final _ | exact g.final _

theorem join_all [DecidableEq J] {S : J → Type} {D : ∀ i, Automaton T (S i)}
    (h : ∀ i, Weights (D i) d b) : Weights (Automaton.sumOf D) d b := by
  constructor
  · exact fun t u => (h _).leaf t u.snd
  · intro t u v
    dsimp only [Automaton.sumOf]
    split
    · exact (h _).unary _ _ _
    exact Bound.zero
  · intro t u v w
    dsimp only [Automaton.sumOf]
    split_ifs
    · exact (h _).split _ _ _ _
    all_goals exact Bound.zero
  exact fun u => (h _).final u.snd

end Weights
end IntervalSums.Flow.TreeGram

