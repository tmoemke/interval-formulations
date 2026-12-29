/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGram
public import IntervalSums.GramEmit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Separating Gram computation from coefficient output

A prepared instance stores the smaller Gram table. The usual LP printer
expands it by table lookups. The four-tape program instead scans its
serialization. The two outputs agree entry for entry.
-/
namespace IntervalSums.Signed.Gram
open Machine Flow.TreeGram

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace Prepared
attribute [local instance] finite equal
variable {n : ℕ} {A Z : Type} [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]
    (p : Prepared n A Z)

theorem row_eq : p.lp.row = row p.entry := by
  funext i j
  exact materialize_eq p.gram i j

def input (keys : List p.Key) := Machine.Blocks.source keys p.entry
def output (keys : List p.Key) := Machine.Blocks.encode keys p.lp.row

theorem run (keys : List p.Key) (hn : keys.Nodup) (hc : ∀ i, i ∈ keys) :
    let x := p.input keys
    let y := p.output keys
    Assemble.Computes Blocks.program (20*x.length+2) x y ∧
    y.length ≤ 3*x.length ∧ Blocks.coefficient keys y = p.lp.row := by
  unfold output
  rw [row_eq]
  obtain ⟨ht,hl⟩ := Blocks.materialize keys p.entry hn
  exact ⟨ht,hl,Blocks.decode keys _ hc⟩

/-- An entry of the intermediate Gram table occurs with a positive sign
in the LP. Thus the original width certificate pays for the input tape. -/
theorem input_length (keys : List p.Key) {w : ℕ} (h : ∀ i j, Fits w (p.lp.row i j)) :
    (p.input keys).length ≤ keys.length * (keys.length * (4*w+8) + 2) + 1 := by
  apply length_matrixTape
  intro i j
  have hw := h (column i) (Blocks.pos j)
  rw [row_eq, Blocks.row_pos] at hw
  exact hw

end Prepared
end IntervalSums.Signed.Gram
