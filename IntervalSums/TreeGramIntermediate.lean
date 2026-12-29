/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramStorage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit lengths of the dynamic program's rational operations

The intermediate values include products before and after the second
child, and partial sums over any subset of the input indices. During
a table lookup at most one summand is nonzero. Its partial sums are
therefore either zero or the stored value.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {S T Q : Type} {D b N : ℕ} {G : System S T} {A : Automaton T Q}
    [Fintype S] [Fintype T] [Fintype Q] [DecidableEq S] [DecidableEq Q]

inductive Coefficient (A : Automaton T Q) : ℚ → Prop
  | leaf (t q) : Coefficient A (A.leaf t q)
  | unary (t q i) : Coefficient A (A.unary t q i)
  | split (t q i j) : Coefficient A (A.split t q i j)
  | final (q) : Coefficient A (A.final q)

omit [Fintype T] [Fintype Q] [DecidableEq Q] in
theorem Weights.coefficient {w : ℚ} (h : Weights A D b) (hw : Coefficient A w) :
    Bound D 1 b w := by
  cases hw with
  | leaf => exact h.leaf ..
  | unary => exact h.unary ..
  | split => exact h.split ..
  | final => exact h.final ..

variable [DecidablePred G.root]

/-- All rational intermediate operations, allowing any summation order. -/
inductive Intermediate (G : System S T) [DecidablePred G.root] (A : Automaton T Q)
    (d : ℕ) : ℚ → Prop
  | zero : Intermediate G A d 0
  | coefficient {w} (h : Coefficient A w) : Intermediate G A d w
  | read (p : S × Q) : Intermediate G A d ((table G A d).read p).val
  | product {w} (h : Coefficient A w) (i a) :
      Intermediate G A d (w * ((table G A d).read (i,a)).val)
  | pair (t q i j a c) (h : G.kids t = .split i j) :
      Intermediate G A d (A.split t q a c * ((table G A d).read (i,a)).val *
        ((table G A d).read (j,c)).val)
  | unary (t q i) (U : Finset Q) :
      Intermediate G A d (∑ a ∈ U, A.unary t q a * ((table G A d).read (i,a)).val)
  | inner (t q i j a) (h : G.kids t = .split i j) (U : Finset Q) :
      Intermediate G A d (∑ c ∈ U, A.split t q a c * ((table G A d).read (i,a)).val *
        ((table G A d).read (j,c)).val)
  | outer (t q i j) (h : G.kids t = .split i j) (U : Finset Q) :
      Intermediate G A d (∑ a ∈ U, ∑ c, A.split t q a c * ((table G A d).read (i,a)).val *
        ((table G A d).read (j,c)).val)
  | tuple (t q) : Intermediate G A d (term G A (table G A d) q t).val
  | state (s q) (U : Finset T) :
      Intermediate G A d (∑ t ∈ U, if G.src t = s then
        (term G A (table G A d) q t).val else 0)
  | finish (s) (U : Finset Q) :
      Intermediate G A d (∑ q ∈ U, A.final q * ((table G A d).read (s,q)).val)
  | root (U : Finset S) :
      Intermediate G A d (∑ s ∈ U, if G.root s then
        ∑ q, A.final q * ((table G A d).read (s,q)).val else 0)
  | output : Intermediate G A d (compute G A d).val

namespace Data

variable (h : Data G A D b) (C : Capacity G N)
include h

omit [DecidableEq S] [DecidableEq Q] [DecidablePred G.root] in
theorem room_bound {x : ℚ} {k a : ℕ} (ht : Room D b a k x) (hi : a ≤ 4) (hk : k ≤ N) :
    Bound D (N+1) ((b^4)^(N+1)) x :=
  (ht.promote h.pos h.den hk).close h.one hi

include C

theorem intermediate_bound (d : ℕ) {x : ℚ} (hx : Intermediate G A d x) :
    Bound D (N+1) ((b^4)^(N+1)) x := by
  have hs := h.stored C d
  have hc (t : T) : C.size (G.src t) - 1 ≤ N :=
    (Nat.sub_le _ _).trans (C.le _)
  have he (t : T) {i j : S} (e : G.kids t = .split i j) :
      Productive G i → Productive G j → C.size i + C.size j ≤ N :=
    fun hi hj => (C.split e hi hj).trans (hc _)
  cases hx with
  | zero => exact Bound.zero
  | coefficient hw =>
    exact h.room_bound (Room.atom (h.weights.coefficient hw)) (by decide) (Nat.zero_le _)
  | read p =>
    have hu := hs.1 p.1 p.2
    have hn := C.le p.1
    have hr := C.pos p.1
    have hh : Room D b 4 (C.size p.1 - 1) ((table G A d).read p).val := by
      unfold Room
      rw [← pow_succ',Nat.sub_add_cancel hr]
      exact hu
    exact h.room_bound hh (by decide) ((Nat.sub_le _ _).trans hn)
  | product hw i a =>
    exact h.room_bound (first_product C hs _ (h.weights.coefficient hw) i a) (by decide) (C.le _)
  | pair t q i j a c e =>
    by_cases hi : Productive G i
    · by_cases hj : Productive G j
      · exact h.room_bound (h.second_product C hs t q i j a c) (by decide) (he t e hi hj)
      simp only [hs.2 j hj,mul_zero]
      exact Bound.zero
    simp only [hs.2 i hi,mul_zero,zero_mul]
    exact Bound.zero
  | unary t q i U => exact h.room_bound (h.unary_sum C hs t q i U) (by decide) (C.le _)
  | inner t q i j a e U =>
    by_cases hi : Productive G i
    · by_cases hj : Productive G j
      · exact h.room_bound (h.split_inner C hs t q i j a U) (by decide) (he t e hi hj)
      simp only [hs.2 j hj,mul_zero,sum_const_zero]
      exact Bound.zero
    simp only [hs.2 i hi,mul_zero,zero_mul,sum_const_zero]
    exact Bound.zero
  | outer t q i j e U =>
    by_cases hi : Productive G i
    · by_cases hj : Productive G j
      · exact h.room_bound (h.split_outer C hs t q i j U) (by decide) (he t e hi hj)
      simp only [hs.2 j hj,mul_zero,sum_const_zero]
      exact Bound.zero
    simp only [hs.2 i hi,mul_zero,zero_mul,sum_const_zero]
    exact Bound.zero
  | tuple t q => exact h.room_bound (h.term_room C hs t q) (by decide) (hc t)
  | state s q U =>
    exact h.room_bound (h.cell_sum C hs s q U) (by decide) ((Nat.sub_le _ _).trans (C.le _))
  | finish s U => exact h.room_bound (h.final_sum C hs s U) (by decide) le_rfl
  | root U => exact h.room_bound (h.root_sum C hs U) (by decide) le_rfl
  | output => exact h.compute_bound C d

theorem intermediate_fits {r : ℕ} (hr : b ≤ 2^r) (d : ℕ) {x : ℚ} (hx : Intermediate G A d x) :
    Fits (r * 4 * (N+1)) x :=
  (h.intermediate_bound C d hx).fits h.pos h.den le_rfl hr

end Data
end IntervalSums.Flow.TreeGram
