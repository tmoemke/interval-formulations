/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetPrint
public import IntervalSums.MachineSingleKeys
public import IntervalSums.MachineCoefficients

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Interpreting the two coefficient blocks of a scalar LP

The order of the visible coordinates is always position by letter,
then score address, each in the order of the original request. The
auxiliary coordinates may use any complete enumerated order. The
row identity includes every padded row and the normalization column.
-/

namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {n H D k K : ℕ} {S A I Z C : Type} [Fintype A] [DecidableEq A]
    [Fintype Z] [DecidableEq Z] (aa : Input A) (zs : Input Z)

def axesOrder (n : ℕ) (aa : Input A) (cs : Input C) (zs : Input Z) :=
  optOrder (sumOrder cs (sumOrder (prodOrder (finOrder n) aa) zs))

def Carries (M : Printed n A Z) (out : Tape) :=
  ∃ (d : Prepared n A Z) (cs : Input d.C),
    M = d.lp ∧
    letI := d.equal
    let ks := (axesOrder n aa cs zs).data
    out = Blocks.encode ks d.lp.row ∧ Blocks.coefficient ks out = d.lp.row

variable {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (M : C → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (Y : Z → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    [Fintype C] [DecidableEq C]
    [Fintype (Decorated.Tuple P X δ H D (TurnRead.rules k))]
    [Fintype (Grammar.Nodes n H D k S)] [DecidableEq (Grammar.Nodes n H D k S)]
    [DecidablePred (Decorated.grammar P X δ H D (TurnRead.rules k)).root]

theorem carries_emit (cs : Input C) :
    Carries aa zs (Grammar.emit M Y K)
      (Blocks.encode (keys n H K aa cs zs).data
        (row (treeMatrix (Decorated.grammar P X δ H D (TurnRead.rules k))
          (fun j => (Grammar.tests (K := K) id M Y j).read)))) := by
  let G := Decorated.grammar P X δ H D (TurnRead.rules k)
  let B := fun j => (Grammar.tests (K := K) id M Y j).read
  let d := Grammar.prepare M Y K
  let xs := sumOrder cs (prodOrder (finOrder (n+1)) (prodOrder (finOrder (H+2))
    (prodOrder flags (finOrder K))))
  have he : d.lp.row = row (treeMatrix G B) := by
    funext i j
    exact output_eq G B i j
  refine ⟨d,xs,rfl,?_,?_⟩
  · exact congrArg (Blocks.encode (keys n H K aa cs zs).data) he.symm
  · exact (Blocks.decode (keys n H K aa cs zs).data (treeMatrix G B)
      (keys n H K aa cs zs).complete).trans he.symm

end IntervalSums.Machine.GramLP
