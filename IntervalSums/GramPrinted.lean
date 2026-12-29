/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramWork
public import IntervalSums.GramJoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A rational matrix and its projected feasible region

The type of nonnegative variables comes with finite enumeration
and equality. The free variables are the letters and scores. The
first matrix coordinate is the constant one.
-/
namespace IntervalSums.Signed.Gram
open Mixed Flow.TreeGram

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

structure Printed (n : ℕ) (A Z : Type) where
  C : Type
  finite : Fintype C
  equal : DecidableEq C
  data : Table (Fields C (axes n A Z) × Fields C (axes n A Z))

namespace Printed

variable {n : ℕ} {S A I Z : Type} [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z] (q : Printed n A Z)

attribute [local instance] finite equal

def size := Fintype.card q.C

def row (i j : Fields q.C (axes n A Z)) := (q.data.read (i,j)).val

def region : Set (((Fin n × A) → ℝ) × (Z → ℝ)) :=
  {v | ∃ w : q.C → ℝ, (∀ c, 0 ≤ w c) ∧
    ∀ i, ∑ j, pack 1 w (Sum.elim v.1 v.2) j * (q.row i j : ℝ) = 0}

def Correct [Fintype I] [Nonempty I] (P : Instance n A S I Z) (μ : I → ℝ)
    (p : Exponent) (ε sizeBound workBound : ℝ) (r L : ℕ) : Prop :=
  Approx (fun z => (P.addr z).index) μ p ε (jointHull P) q.region ∧
  (q.size:ℝ) ≤ sizeBound ∧ ∃ w : ℕ, (∀ i j, Fits w (q.row i j)) ∧
    (((q.data.ops * (L + Grammar.stepBits w)^r : ℕ) : ℝ) ≤ workBound)

theorem Correct.joint [Fintype I] [Nonempty I] {P : Instance n A S I Z} {μ : I → ℝ}
    {p : Exponent} {ε u v : ℝ} {r L : ℕ} (h : q.Correct P μ p ε u v r L) :
    JointLP P μ p ε u :=
  ⟨q.C,q.finite,h.2.1,(fun i j => q.row i j),q.region,h.1,fun _ _ => Iff.rfl⟩

end Printed
end IntervalSums.Signed.Gram
