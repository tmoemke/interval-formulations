/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTests
public import IntervalSums.VerifierFibres

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A three-state automaton for a product on one selected subtree

The first state ignores a subtree. The second multiplies the local
weights throughout it. The third searches for the start, using an
additive weight there. In particular all tests routed from one source
share the same three states, regardless of the number of marks.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset

abbrev SliceState := Option Bool

theorem slice_card : Fintype.card SliceState = 3 := by simp [SliceState]

variable {T J : Type} (f g : T → ℚ)

def subproduct (g : T → ℚ) : Tree T → ℚ
  | .leaf t => g t
  | .unary t x => g t * subproduct g x
  | .split t x y => g t * (subproduct g x * subproduct g y)

def slices : Tree T → ℚ
  | .leaf t => f t * g t
  | .unary t x => f t * (g t * subproduct g x) + slices x
  | .split t x y => f t * (g t * (subproduct g x * subproduct g y)) +
      (slices x + slices y)

def slice : Automaton T SliceState where
  leaf t
    | none => 1
    | some false => g t
    | some true => f t * g t
  unary t q i := match q, i with
    | none, none => 1
    | some false, some false => g t
    | some true, some false => f t * g t
    | some true, some true => 1
    | _, _ => 0
  split t q i j := match q, i, j with
    | none, none, none => 1
    | some false, some false, some false => g t
    | some true, some false, some false => f t * g t
    | some true, some true, none => 1
    | some true, none, some true => 1
    | _, _, _ => 0
  final q := if q = some true then 1 else 0

def part (x : Tree T) : SliceState → ℚ
  | none => 1
  | some false => subproduct g x
  | some true => slices f g x

theorem slice_run (x : Tree T) (q : SliceState) :
    (slice f g).run x q = part f g x q := by
  induction x generalizing q with
  | leaf => rcases q with _|(_|_) <;> rfl
  | unary t x ih =>
    rw [run]
    rcases q with _|(_|_) <;>
      simp only [Fintype.sum_option,Fintype.sum_bool,ih] <;> simp [part,slice,subproduct,slices,mul_assoc,add_comm]
  | split t x y ih jh =>
    rw [run]
    rcases q with _|(_|_) <;>
      simp only [Fintype.sum_option,Fintype.sum_bool,ih,jh] <;> simp [part,slice,subproduct,slices] <;> ring

theorem slice_value (x : Tree T) : (slice f g).value x = slices f g x := by
  simp only [value,slice_run]
  simp [slice,part]

theorem slice_factor (x : Tree T) (c : ℚ)
    (h : ∀ y ∈ x.subtrees, f y.top ≠ 0 → subproduct g y = c) :
    (slice f g).value x = (additive f).value x * c := by
  rw [slice_value,additive_value]
  induction x with
  | leaf t =>
    rw [slices,subtotal]
    by_cases hf : f t = 0
    · simp [hf]
    exact congrArg (f t * ·) (h (.leaf t) (by simp [Tree.subtrees]) hf)
  | unary t x ih =>
    rw [slices,subtotal,ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy)),add_mul]
    by_cases hf : f t = 0
    · simp [hf]
    exact congrArg (· + _) (congrArg (f t * ·) (h _ List.mem_cons_self hf))
  | split t x y ih jh =>
    rw [slices,subtotal,
      ih (fun _ hy => h _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hy)))),
      jh (fun _ hy => h _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hy)))),
      add_mul,add_mul]
    by_cases hf : f t = 0
    · simp [hf]
    exact congrArg (· + _) (congrArg (f t * ·) (h _ List.mem_cons_self hf))

theorem subproduct_congr (x : Tree T) (h : ∀ y ∈ x.subtrees, f y.top = g y.top) :
    subproduct f x = subproduct g x := by
  induction x with
  | leaf t => exact h (.leaf t) (by simp [Tree.subtrees])
  | unary t x ih =>
    have he : f t = g t := h _ List.mem_cons_self
    rw [subproduct,subproduct,he,ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy))]
  | split t x y ih jh =>
    have he : f t = g t := h _ List.mem_cons_self
    rw [subproduct,subproduct,he,
      ih (fun _ hy => h _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hy)))),
      jh (fun _ hy => h _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hy))))]

theorem subproduct_prod (x : Tree T) (s : Finset J) (r : J → T → ℚ) :
    subproduct (fun t => ∏ i ∈ s, r i t) x = ∏ i ∈ s, subproduct (r i) x := by
  induction x <;> simp only [subproduct,prod_mul_distrib, *]

end IntervalSums.Flow.TreeGram.Automaton
