/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The machine theorem for the expanded grammar

Starting with a binary encoding of the tensor transitions, one fixed
machine computes the LP whose projection is specified by the signed
records. The number of accepted trees does not enter the resource bound.
-/
namespace IntervalSums.Machine

namespace Schedule
open Multitape SumProgram

def execute (fuel : Nat) (src : Tape) : Option Tape :=
  (runUntil program.machine fuel (setup (program.start, streams src []))).map
    fun r => outputBits r.2.2.src

theorem execute_of_computes {t : Nat} {x y : Tape} (h : Assemble.Computes program t x y) :
    execute t x = some y := by
  obtain ⟨k,hk,q,hr,_⟩ := h
  have he := (runUntil_iff program.machine).mpr ⟨hk,hr⟩
  rw [execute, he, Option.map_some]
  exact congrArg some (outputBits_strip _)

theorem size_mono {n m k l m' k' l' : Nat} (hm : m ≤ m') (hk : k ≤ k') (hl : l ≤ l') :
    size n m k l ≤ size n m' k' l' := by
  unfold size bodySize
  exact Nat.add_le_add (by omega) (Nat.add_le_add (by omega) (Nat.mul_le_mul_left n (by omega)))

end Schedule

namespace AllGram
open Signed Signed.Gram Flow Flow.TreeGram
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

def inputBound (s t m a k w : ℕ) :=
  Schedule.size s (updateSize a t k w) (finalSize m a s k w) (a * (4*w+7))

def timeBound (s t m a k w : ℕ) :=
  2 * Schedule.cost s (updateSize a t k w) (finalSize m a s k w) (a * (4*w+7))

variable {S T C D : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i j, Input (Q i × Q j)) (order : Input (Signed.Fields C D))
    (o : Input (Index S Q)) [DecidableEq C] [DecidableEq D]
    {d b N r k : ℕ} (h : ∀ i, Data G (A i) d b) (c : Capacity G N)
    (hr : b ≤ 2^r) (hq : ∀ i, Fintype.card (Q i) ≤ k)

include h c hr hq in
theorem resources :
    let m := order.data.length
    let a := o.data.length
    let x := input G A ts ss qs order.data o
    let y := Blocks.encode order.data (row (treeMatrix G A))
    let w := 8*r*(N+1)
    x.length ≤ inputBound (Fintype.card S) (Fintype.card T) m a k w ∧
    Assemble.Computes Schedule.program (timeBound (Fintype.card S) (Fintype.card T) m a k w) x y := by
  have hu := update_length G A ts qs o h c hr hq
  have hf := final_length G A ss qs order.data o h c hr hq
  constructor
  · have hl := stored G A o h c hr 0
    rw [initial] at hl
    rw [input, Schedule.input_length]
    exact Schedule.size_mono hu hf hl
  · apply (computes G A ts ss qs order.data o h c hr order.nodup).mono
    exact Nat.mul_le_mul_left 2 (Schedule.monotone hu hf)

variable [Fintype C] [Fintype D]

omit [DecidableEq S] [DecidableEq C] [DecidableEq D] [∀ i, DecidableEq (Q i)] in
include hq in
theorem count :
    o.data.length ≤ order.data.length^2 * (Fintype.card S * k^2) := by
  simp only [GramDot.length_order, Index, Fintype.card_sigma, Fintype.card_prod]
  let m := Fintype.card (Signed.Fields C D)
  rw [pow_two, Nat.mul_assoc]
  have sum_le {f : Signed.Fields C D → ℕ} {u : ℕ} (hf : ∀ i, f i ≤ u) :
      ∑ i, f i ≤ m * u := by
    simpa [m] using Finset.sum_le_card_nsmul Finset.univ f u (fun i _ => hf i)
  apply sum_le
  intro i
  apply sum_le
  intro j
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hq i) (hq j))

include h c hr hq in
theorem formulation [Fintype (Legal G)]
    (M : Legal G → C → ℝ) (Y : Legal G → D → ℝ)
    (ha : ∀ (x : Legal G) i, ((A i).value x.val : ℝ) = pack 1 (M x) (Y x) i) :
    let m := order.data.length
    let a := o.data.length
    let w := 8*r*(N+1)
    let x := input G A ts ss qs order.data o
    let t := timeBound (Fintype.card S) (Fintype.card T) m a k w
    a ≤ m^2 * (Fintype.card S * k^2) ∧
    x.length ≤ inputBound (Fintype.card S) (Fintype.card T) m a k w ∧
    ∃ y, Assemble.Computes Schedule.program t x y ∧ Schedule.execute t x = some y ∧
      (∀ i j, Blocks.coefficient order.data y i j = ((outputTable G A).read (i,j)).val) ∧
      ∀ z : D → ℝ, projects M Y z ↔
        ∃ v : Aux C D → ℝ, (∀ i, 0 ≤ v i) ∧
          ∀ i, ∑ j, pack 1 v z j * (Blocks.coefficient order.data y i j : ℝ) = 0 := by
  obtain ⟨hl,ht⟩ := resources G A ts ss qs order o h c hr hq
  refine ⟨count order o hq, hl, _, ht, Schedule.execute_of_computes ht, ?_, ?_⟩
  · intro i j
    rw [Blocks.decode order.data _ order.complete, output_eq]
  · intro z
    simp only [Blocks.decode order.data _ order.complete, output_correct G A M Y ha, output_eq]

end AllGram
end IntervalSums.Machine
