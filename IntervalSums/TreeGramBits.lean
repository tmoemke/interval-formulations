/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramIntermediate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit sizes for a pair of rational tree automata and for the matrix

If D, all absolute numerators and all three index set sizes are at
most 2^r, and N bounds the certified sizes of grammar subtrees, every
stored rational uses at most 8r(N+1)+1 bits each for the unsigned
numerator and denominator, plus a sign. During a single arithmetic
operation the unreduced products and sums use at most twice this
many bits.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {S T Q R L : Type} {D b N r : ℕ} {x y : ℚ}

theorem Fits.bits (h : Fits r x) :
    x.num.natAbs.log2 + 1 ≤ r+1 ∧ x.den.log2 + 1 ≤ r+1 := by
  have he {k : ℕ} (hk : k ≤ 2^r) : k.log2 + 1 ≤ r+1 := by
    by_cases hz : k = 0
    · simp [hz]
    apply (Nat.log2_lt hz).mpr
    exact hk.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  exact ⟨he h.1,he h.2⟩

theorem Fits.unreduced (hx : Fits r x) (hy : Fits r y) :
    x.den * y.den ≤ 2^(r+r) ∧ (x.num * y.num).natAbs ≤ 2^(r+r) ∧
    (x.num * ↑y.den + y.num * ↑x.den).natAbs ≤ 2^(r+r+1) := by
  rw [Int.natAbs_mul,pow_succ _ (r+r),pow_add]
  refine ⟨Nat.mul_le_mul hx.2 hy.2,Nat.mul_le_mul hx.1 hy.1,?_⟩
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,mul_two]
  exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hy.1 hx.2)

variable [Fintype S] [Fintype T] [Fintype Q] [Fintype R]
    [DecidableEq S] [DecidableEq Q] [DecidableEq R]
    {G : System S T} [DecidablePred G.root]
    {A : Automaton T Q} {B : Automaton T R}

/-- A partial key scan during table lookup. The table stores one cell
per key in noninitial rounds, so only this one cell can contribute. -/
theorem partial_read (d : ℕ) (p : S × Q) (U : Finset (S × Q)) :
    Intermediate G A d (∑ i ∈ U, if i = p then ((table G A d).read i).val else 0) := by
  rw [Finset.sum_ite_eq']
  split
  · exact .read p
  exact .zero

theorem entry_intermediate_fits (hA : Data G A D b) (hB : Data G B D b)
    (C : Capacity G N) (hr : b ≤ 2^r) (d : ℕ)
    (hx : Intermediate G (A.tensor B) d x) :
    Fits (8 * r * (N+1)) x := by
  have hb : b^2 ≤ 2^(r*2) := by rw [pow_mul]; exact Nat.pow_le_pow_left hr _
  rw [show 8*r = r*2*4 by omega]
  exact (hA.tensor hB).intermediate_fits C hb d hx

theorem entry_fits (hA : Data G A D b) (hB : Data G B D b)
    (C : Capacity G N) (hr : b ≤ 2^r) :
    Fits (8 * r * (N+1)) (entry G A B).val :=
  entry_intermediate_fits hA hB C hr (Fintype.card S) .output

/-- Every pair admits the same denominator, so the entire matrix
can be cleared with one integer, irrespective of the number of rows. -/
theorem entry_scaled (hA : Data G A D b) (hB : Data G B D b)
    (C : Capacity G N) (hr : b ≤ 2^r) :
    ∃ z : ℤ, (entry G A B).val = (z:ℚ) / (D:ℚ)^(2 * (N+1)) ∧
      z.natAbs ≤ 2^(8 * r * (N+1)) := by
  obtain ⟨z,hz,he⟩ := (hA.tensor hB).compute_bound C (Fintype.card S)
  refine ⟨z,?_,he.trans ?_⟩
  · rw [entry,hz,Nat.cast_pow,pow_mul (D:ℚ)]
  rw [show 8*r = r*2*4 by omega,pow_mul,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hr _) _) _

section Matrix
variable [Fintype L] [DecidableEq L] {U : L → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (A : ∀ i, Automaton T (U i))

theorem matrix_fits (hA : ∀ i, Data G (A i) D b) (C : Capacity G N)
    (hr : b ≤ 2^r) (i j : L) :
    Fits (8 * r * (N+1)) ((matrix G A).read (i,j)).val := by
  rw [matrix_get]
  exact entry_fits (hA i) (hA j) C hr

end Matrix
end IntervalSums.Flow.TreeGram
