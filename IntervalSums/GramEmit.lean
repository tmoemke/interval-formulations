/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPrinted

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Materializing the Gram program with its variable alphabet
-/
namespace IntervalSums.Signed.Gram
open Flow.TreeGram

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Prepared (n : ℕ) (A Z : Type) where
  C : Type
  finite : Fintype C
  equal : DecidableEq C
  gram : Table (Fields C (axes n A Z) × Fields C (axes n A Z))

namespace Prepared
attribute [local instance] finite equal
variable {n : ℕ} {A Z : Type} [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]
    (p : Prepared n A Z)

abbrev Key := Fields p.C (axes n A Z)
def entry (i j : p.Key) := (p.gram.read (i,j)).val

def lp : Printed n A Z :=
  ⟨Aux p.C (axes n A Z), inferInstance, inferInstance, materialize p.gram⟩

end Prepared

namespace Grammar

def prepare {n H D k : ℕ} {S A I Z C : Type} [DecidableEq A]
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (M : C → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (Y : Z → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (K : ℕ) [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (Decorated.Tuple P X δ H D (TurnRead.rules k))]
    [Fintype (Nodes n H D k S)] [DecidableEq (Nodes n H D k S)]
    [DecidablePred (Decorated.grammar P X δ H D (TurnRead.rules k)).root] :
    Prepared n A Z :=
  ⟨Columns C n H K, inferInstance, inferInstance,
    matrix (Decorated.grammar P X δ H D (TurnRead.rules k))
      (fun i => (tests (K := K) id M Y i).read)⟩

def emit {n H D k : ℕ} {S A I Z C : Type} [DecidableEq A]
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (M : C → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (Y : Z → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (K : ℕ) [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (Decorated.Tuple P X δ H D (TurnRead.rules k))]
    [Fintype (Nodes n H D k S)] [DecidableEq (Nodes n H D k S)]
    [DecidablePred (Decorated.grammar P X δ H D (TurnRead.rules k)).root] : Printed n A Z :=
  (prepare M Y K).lp

end Grammar
end IntervalSums.Signed.Gram
