/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Small automata valid under a local hypothesis

The cost is a bound on the number of bits for one state. Gating
a conditional test requires its correctness only on the indicated
trees. The remaining trees can have arbitrary runs.
-/
namespace IntervalSums.Signed.Gram
open Classical Finset Flow.TreeGram Flow.TreeGram.Automaton
noncomputable section

variable {Ω T J : Type}

def Under (x : Ω → Flow.Tree T) (guard : Ω → Prop) (cost : ℕ) (f : Ω → ℝ) : Prop :=
  ∃ A : Test T, Fintype.card A.State ≤ 2^cost ∧ Bits A.read ∧
    ∀ ω, guard ω → (A.read.value (x ω) : ℝ) = f ω

namespace Under
variable {x : Ω → Flow.Tree T} {g g' : Ω → Prop} {d d' : ℕ} {f f' : Ω → ℝ}

theorem mk {Q : Type} [Fintype Q] [DecidableEq Q] (A : Automaton T Q)
    (hc : Fintype.card Q ≤ 2^d) (hb : Bits A)
    (he : ∀ ω, g ω → (A.value (x ω) : ℝ) = f ω) : Under x g d f :=
  ⟨test A,hc,hb,he⟩

theorem mono (h : Under x g d f) (hd : d ≤ d') : Under x g d' f := by
  obtain ⟨A,hc,hb,he⟩ := h
  exact ⟨A,hc.trans (Nat.pow_le_pow_right (by decide) hd),hb,he⟩

theorem restrict (h : Under x g d f) (hg : ∀ ω, g' ω → g ω) : Under x g' d f := by
  obtain ⟨A,hc,hb,he⟩ := h
  exact ⟨A,hc,hb,fun ω hω => he ω (hg ω hω)⟩

theorem congr (h : Under x g d f) (hf : ∀ ω, g ω → f ω = f' ω) :
    Under x g d f' := by
  obtain ⟨A,hc,hb,he⟩ := h
  exact ⟨A,hc,hb,fun ω hω => (he ω hω).trans (hf ω hω)⟩

theorem constant (q : ℚ) (hq : Bit q) : Under x g d (fun _ => (q : ℝ)) :=
  mk (Automaton.constant q) (by rw [Fintype.card_unit]; exact Nat.two_pow_pos d)
    (Bits.constant hq) (by simp)

theorem zero : Under x g d (fun _ => 0) := by
  simpa using (constant (x := x) (g := g) (d := d) _ Bit.zero)

theorem one : Under x g d (fun _ => 1) := by
  simpa using (constant (x := x) (g := g) (d := d) _ Bit.one)

theorem indicator (p : Prop) [Decidable p] :
    Under x g d (fun _ => if p then 1 else 0) := by
  by_cases h : p
  · simp only [h,if_true]; exact one
  simp only [h,if_false]; exact zero

theorem vacuous (h : ∀ ω, ¬g ω) : Under x g d f :=
  zero.congr fun ω hω => (h ω hω).elim

theorem prod [Fintype J] {k : J → ℕ} {a : J → Ω → ℝ} (h : ∀ i, Under x g (k i) (a i)) :
    Under x g (∑ i, k i) (fun ω => ∏ i, a i ω) := by
  unfold Under at h
  choose A hc hb he using h
  refine mk (productOf fun i => (A i).read) ?_ (Bits.productOf hb) ?_
  · rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i _ => hc i)
  intro ω hω
  rw [productOf_value,Rat.cast_prod]
  exact prod_congr rfl fun i _ => he i ω hω

theorem mul_if (h : Under x g d f) (h' : Under x g' d' f')
    (hh : ∀ ω, g ω → f ω ≠ 0 → g' ω) :
    Under x g (d+d') (fun ω => f ω * f' ω) := by
  obtain ⟨A,hc,hb,he⟩ := h
  obtain ⟨B,hc',hb',he'⟩ := h'
  refine mk (A.read.tensor B.read) ?_ ?_ ?_
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul hc hc'
  · exact ⟨fun _ _ => (hb.leaf _ _).mul (hb'.leaf _ _),
      fun _ _ _ => (hb.unary _ _ _).mul (hb'.unary _ _ _),
      fun _ _ _ _ => (hb.split _ _ _ _).mul (hb'.split _ _ _ _),
      fun _ => (hb.final _).mul (hb'.final _)⟩
  intro ω hω
  rw [tensor_value,Rat.cast_mul,he _ hω]
  by_cases hn : f ω = 0
  · rw [hn,zero_mul,zero_mul]
  rw [he' _ (hh ω hω hn)]

theorem mul (h : Under x g d f) (h' : Under x g d' f') :
    Under x g (d+d') (fun ω => f ω * f' ω) :=
  h.mul_if h' fun _ he _ => he

end Under
end
end IntervalSums.Signed.Gram
