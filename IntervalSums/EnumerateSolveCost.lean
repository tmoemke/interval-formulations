/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateSort
public import IntervalSums.EnumerateScan
public import IntervalSums.EnumerateRun

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A counted implementation of the rational solver
-/
namespace IntervalSums.Enumerate
open Flow Protocol

set_option synthInstance.maxSize 4096
set_option maxRecDepth 3000

namespace Counted
variable {S T R : Type} (G : System S T) [Add R] [LinearOrder R]
  [DecidableEq S] [DecidablePred G.root] (f : T → R)

def solve (ts : List T) : System.Entry T R × ℕ :=
  let v := sort G.above ts
  let t := scan G f v.1
  (t.answer,v.2+t.visits)

theorem solve_spec (ts : List T) : (solve G f ts).1 = (G.solve f ts).answer ∧
    (solve G f ts).2 ≤ 17*(ts.length+1)^2 := by
  obtain ⟨hl,ht⟩ := sort_spec G.above ts
  simp only [solve,hl,System.solve,System.ordered,(scan_eq G f _).2,true_and]
  have hs := (scan_cost G f (ts.mergeSort G.above)).2
  rw [List.length_mergeSort] at hs
  apply (Nat.add_le_add ht hs).trans
  nlinarith [Nat.zero_le ts.length]

end Counted

attribute [local instance] stateDecEq tagDecEq sourceDecEq
variable {n H D m : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}
    [DecidableEq S] (hD : 0 < D) (s : Input S) (a : Input A)
    (judge : Test P X δ H D W) (roots : Roots P X δ H D W)
    (f : Decorated.Tuple P X δ H D W → ℚ)

def counted :=
  letI : DecidablePred (Decorated.grammar P X δ H D W).root := roots
  let l := tuples judge hD s a
  let t := Counted.solve (Decorated.grammar P X δ H D W) f l.entries
  (t.1,l.visits+t.2)

theorem counted_spec :
    (counted hD s a judge roots f).1 = (run hD s a judge roots f).answer ∧
    (counted hD s a judge roots f).2 ≤
      (tuples judge hD s a).visits + 17*((tuples judge hD s a).entries.length+1)^2 := by
  letI : DecidablePred (Decorated.grammar P X δ H D W).root := roots
  have ht := Counted.solve_spec (Decorated.grammar P X δ H D W) f (tuples judge hD s a).entries
  exact ⟨ht.1,Nat.add_le_add_left ht.2 _⟩

end IntervalSums.Enumerate
