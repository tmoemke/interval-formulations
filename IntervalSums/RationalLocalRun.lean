/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalVisitCost
public import IntervalSums.RationalOutput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local work of the finite dynamic program

Replace the annotation tests and prices with their metered versions.
The solver's answer and visit count are unchanged. Charging the full
annotation overhead at every visit bounds the local arithmetic even
when every nested loop runs to capacity.
-/
namespace IntervalSums.Enumerate.Local
open Protocol

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 8192

variable {n H B : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w) [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

def judge (X : Fin n → A → ℕ) (d : ℚ) (m : ℕ) :
    Test P X (d:ℝ) H B (localRules P L w m (D.field m)) :=
  decideLegal P X d _
    (fun l u b => decidable_of_iff _ (leaf_iff D b l u))
    (fun h l j u b x y => decidable_of_iff _ (node_iff D h l j u b x y))

def play {m : ℕ} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}
    (eq : DecidableEq (Decorated.State n H B S (Tag n m)))
    (h : 0 < B) (s : Input S) (a : Input A) (j : Test P X δ H B W)
    (rt : Roots P X δ H B W) (f : Decorated.Tuple P X δ H B W → ℚ) :
    Option (List A) × ℕ :=
  letI : DecidableEq (Decorated.State n H B S (Tag n m)) := eq
  letI : DecidablePred (Decorated.grammar P X δ H B W).root := rt
  let l := tuples j h s a
  let t := Counted.solve (Decorated.grammar P X δ H B W) f l.entries
  ((t.1.bind (fun z => extract z.1)).map List.ofFn,l.visits + t.2 + outputAllowance n H)

def solve (X : Fin n → A → ℕ) (d : ℚ) (m : ℕ) (h : 0 < B)
    (s : Input S) (a : Input A) (c : Fin n → A → ℚ) : Option (List A) × ℕ :=
  play stateEq h s a (judge D X d m) (roots X d m (D.field m))
    (cost c (fun e l u b => (price D e l u b).1))

theorem solve_eq (X : Fin n → A → ℕ) (d : ℚ) (m : ℕ) (h : 0 < B)
    (s : Input S) (a : Input A) (c : Fin n → A → ℚ) :
    solve D X d m h s a c = D.solve X d m h s a c := by
  have hj : judge (B := B) D X d m = D.coords.judge X d m (D.field m) :=
    Subsingleton.elim _ _
  have hp : (fun e l u b => (price D e l u b).1) = D.price m :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => price_val ..
  have hs : stateEq (H := H) (B := B) (S := S) (m := m) (n := n) =
      sourceDecEq := Subsingleton.elim _ _
  rw [solve,PriceData.solve,hj,hp,hs]
  rfl

end IntervalSums.Enumerate.Local

