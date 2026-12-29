/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderSize
public import IntervalSums.MachineFormulation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A uniform tape machine from an ordinary grammar and individual readers

The unexpanded tables have a polynomial bit bound. The machine generates
all product states, handles each arity of the grammar, computes the tensor
coefficients, resolves addresses, evaluates the recurrence and prints the
LP. Its control is fixed before the input types and their sizes are given.
-/
namespace IntervalSums.Machine.ReaderData
open Signed Signed.Gram Flow Flow.TreeGram
open Enumerate (Input)
open SumProgram
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

def Universal (p : Prog) (d : Nat) : Prop :=
  ∀ {S T C D : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i, Input (Q i)) (ks : Input (Signed.Fields C D))
    [DecidableEq C] [DecidableEq D] (w : ℕ),
    AllGram.Width G A w →
      let x := input (data G A ts ss qs ks)
      Assemble.Computes p (2*(x.length+w+2)^d) x
        (Blocks.encode ks.data (Signed.Gram.row (treeMatrix G A)))

theorem tapes : ∃ (p : Prog) (d : Nat), Universal p d := by
  obtain ⟨p,d,h⟩ := uniform
  refine ⟨p,d,?_⟩
  intro S T C D _ _ _ _ G _ Q _ _ A ts ss qs ks _ _ w hw
  apply Assemble.realize
  apply h
  rw [build_eq]
  exact Named.evaluate G A ts ss (pairOrder qs) ks.data (order ss qs ks) _
    (ref_inj ss qs ks) hw ks.nodup

variable {p : Prog} {degree : Nat} (hp : Universal p degree)
    {S T C D : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i, Input (Q i)) (ks : Input (Signed.Fields C D))
    [DecidableEq C] [DecidableEq D]
    {d b N r k : Nat} (h : ∀ i, Data G (A i) d b) (c : Capacity G N)
    (hr : b ≤ 2^r) (hq : ∀ i, Fintype.card (Q i) ≤ k)

def bound (s t m k r N : Nat) :=
  grammarSize (s+t+m+k+(4*(r*4*(N+1))+7))

include hp h c hr hq in
theorem Universal.formulation [Fintype C] [Fintype D] [Fintype (Legal G)]
    (M : Legal G → C → ℝ) (Y : Legal G → D → ℝ)
    (ha : ∀ (x : Legal G) i, ((A i).value x.val : ℝ) = pack 1 (M x) (Y x) i) :
    let l := bound (Fintype.card S) (Fintype.card T) ks.data.length k r N
    let x := input (data G A ts ss qs ks)
    x.length ≤ l ∧
    ∃ y, Assemble.Computes p (2*(l+8*r*(N+1)+2)^degree) x y ∧
      (∀ i j, Blocks.coefficient ks.data y i j = ((outputTable G A).read (i,j)).val) ∧
      ∀ z : D → ℝ, projects M Y z ↔
        ∃ v : Aux C D → ℝ, (∀ i, 0 ≤ v i) ∧
          ∀ i, ∑ j, pack 1 v z j * (Blocks.coefficient ks.data y i j : ℝ) = 0 := by
  intro l x
  have he : x.length ≤ l := by
    unfold l bound
    apply input_le G A ts ss qs ks h c hr
    · omega
    · rw [GramDot.length_order]; omega
    · omega
    · rw [GramDot.length_order]; omega
    · intro i
      rw [GramDot.length_order]
      have := hq i
      omega
  have ht := hp G A ts ss qs ks (8*r*(N+1))
    (fun i j _ _ => entry_intermediate_fits (h i) (h j) c hr _)
  refine ⟨he,_,ht.mono ?_,?_,?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_right he _) _) _)
  · intro i j
    rw [Blocks.decode ks.data _ ks.complete,output_eq]
  · intro z
    simp only [Blocks.decode ks.data _ ks.complete,output_correct G A M Y ha,output_eq]

end IntervalSums.Machine.ReaderData
