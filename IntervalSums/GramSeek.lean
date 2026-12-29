/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Multiplicative tests at the first qualifying subtree

Processing left children first selects the first block after a cut.
Processing right children first selects the last block before it.
An additional state checks that an earlier branch has no qualifying
root, independently of the factors in the selected subtree.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset
variable {T : Type}

abbrev SeekState := Bool × Bool

def visits (right : Bool) : Tree T → List (Tree T)
  | .leaf t => [.leaf t]
  | .unary t x => .unary t x :: visits right x
  | .split t x y => .split t x y :: if right then visits right x ++ visits right y
    else visits right y ++ visits right x

theorem mem_visits {x y : Tree T} {right : Bool} :
    y ∈ visits right x ↔ y ∈ x.subtrees := by
  induction x with
  | leaf => rfl
  | unary _ _ ih => simp only [visits,Tree.subtrees,List.mem_cons,ih]
  | split _ _ _ ih jh =>
    cases right <;> simp only [visits,Tree.subtrees,List.mem_cons,List.mem_append,
      Bool.false_eq_true,if_false,if_true,ih,jh]
    tauto

variable (right : Bool) (p : T → Bool) (g : T → ℚ)

def seek : Automaton T SeekState where
  leaf t
    | (false,false) => 1
    | (false,true) => g t
    | (true,false) => if p t then 0 else 1
    | (true,true) => if p t then g t else 0
  unary t q i := match q, i with
    | (false,false), (false,false) => 1
    | (false,true), (false,true) => g t
    | (true,false), (true,false) => if p t then 0 else 1
    | (true,true), (false,true) => if p t then g t else 0
    | (true,true), (true,true) => if p t then 0 else 1
    | _, _ => 0
  split t q i j := match q, i, j with
    | (false,false), (false,false), (false,false) => 1
    | (false,true), (false,true), (false,true) => g t
    | (true,false), (true,false), (true,false) => if p t then 0 else 1
    | (true,true), (false,true), (false,true) => if p t then g t else 0
    | (true,true), (true,true), (false,false) => if !p t && right then 1 else 0
    | (true,true), (true,false), (true,true) => if !p t && right then 1 else 0
    | (true,true), (false,false), (true,true) => if !p t && !right then 1 else 0
    | (true,true), (true,true), (true,false) => if !p t && !right then 1 else 0
    | _, _, _ => 0
  final q := if q = (true,true) then 1 else 0

def found (x : Tree T) := (visits right x).find? fun y => p y.top

def seekPart (x : Tree T) : SeekState → ℚ
  | (false,false) => 1
  | (false,true) => subproduct g x
  | (true,false) => if (found right p x).isSome then 0 else 1
  | (true,true) => ((found right p x).map (subproduct g)).getD 0

theorem found_split (t : T) (x y : Tree T) :
    found right p (.split t x y) = if p t then some (.split t x y)
      else if right then (found right p x).or (found right p y)
        else (found right p y).or (found right p x) := by
  cases right <;> cases hp : p t <;> simp [found,visits,Tree.top,hp,List.find?_append]

set_option maxHeartbeats 800000 in
theorem seek_run (x : Tree T) (q : SeekState) :
    (seek right p g).run x q = seekPart right p g x q := by
  induction x generalizing q with
  | leaf t =>
    rw [run]
    rcases q with ⟨_|_,_|_⟩ <;> cases hp : p t <;> simp [seek,seekPart,subproduct,found,visits,Tree.top,hp]
  | unary t x ih =>
    rw [run]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,ih]
    rcases q with ⟨_|_,_|_⟩ <;> cases hp : p t <;>
      simp [seek,seekPart,found,visits,Tree.top,hp,subproduct]
  | split t x y ih jh =>
    rw [run]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,ih,jh]
    rcases q with ⟨_|_,_|_⟩ <;> simp only [seek,seekPart,subproduct,found_split,
      zero_mul,mul_one,add_zero,zero_add,mul_assoc]
    all_goals
      cases hx : found right p x <;> cases hy : found right p y <;> cases right <;>
        cases hp : p t <;> simp [subproduct]

theorem seek_value (x : Tree T) :
    (seek right p g).value x = ((found right p x).map (subproduct g)).getD 0 := by
  simp only [value,Fintype.sum_prod_type,Fintype.sum_bool,seek_run]
  simp [seek,seekPart]

theorem seek_bits (hg : ∀ t, Bit (g t)) : Bits (seek right p g) := by
  constructor
  · intro t q
    rcases q with ⟨_|_,_|_⟩ <;> simp only [seek] <;> try split
    all_goals first | exact Bit.zero | exact Bit.one | exact hg t
  · intro t q i
    rcases q with ⟨_|_,_|_⟩ <;> rcases i with ⟨_|_,_|_⟩ <;> simp only [seek] <;> try split
    all_goals first | exact Bit.zero | exact Bit.one | exact hg t
  · intro t q i j
    rcases q with ⟨_|_,_|_⟩ <;> rcases i with ⟨_|_,_|_⟩ <;> rcases j with ⟨_|_,_|_⟩ <;>
      simp only [seek] <;> try split
    all_goals first | exact Bit.zero | exact Bit.one | exact hg t
  exact fun q => Bit.indicator _

end IntervalSums.Flow.TreeGram.Automaton
