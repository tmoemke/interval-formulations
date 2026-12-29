/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointLPInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a scalar transition printer from a vector network

Reverse the suffix of the printed plan to get the layers in order.
A zero budget removes each edge with positive failure charge. The
auxiliary scalar linear costs are zero throughout.
-/

namespace IntervalSums.Machine.JointLP
open Path.Compile Path.Counter

def guardStage {V G : Type} (b : Stage V G) (δ : Rat) : Stage V G :=
  { b with allow := fun e => b.allow e && decide (δ = 0 → b.reward e = 0), reward := fun _ => 0 }

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape} {δ : ι → Rat}
    {V G : ι → Type} {p : (i : ι) → Plan (V i) (G i) (n i)}
    {b : (i : ι) → Stage (V i) (G i)}

theorem guardPT (h : PT R x (fun i => (b i).input)) (ht : PT R x (fun i => ratField (δ i))) :
    PT R x (fun i => (guardStage (b i) (δ i)).input) := by
  let ls := fun i => (b i).order.data
  let ix := fun j : StepIndex ls => j.1
  unfold Stage.input Stage.entry at h
  have v := h.localInput
  have z := v.left
  have w := z.right.right.right
  have h0 := (v.right.comp (ht.pull ix)).eqRat (b := fun _ => 0) (PT.const v.input _)
  have hc := w.right.eqRat (b := fun _ => 0) (PT.const v.input _)
  have hr := h0.truth.impBit hc.truth
  have hu := (w.left.ite hr (PT.const v.input [false])).eq
    (z := fun j => [(guardStage (b (ix j)) (δ (ix j))).allow (record ls j)]) (by
      intro j
      dsimp only [guardStage,ix,ls]
      simp only [ScalePT.bit]
      split <;> simp_all only [Bool.false_and, Bool.true_and,
        List.cons.injEq, and_true, decide_eq_decide, Bool.not_eq_true])
  exact h.tabulate _ (z.left.pair (z.right.left.pair
    (z.right.right.left.pair (hu.pair (PT.const v.input (ratField 0))))))

theorem ordered (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (fun j => ((p i).stage j).input) (List.finRange (n i+1))) := by
  unfold Plan.input Plan.rest at h
  apply (h.left.pair (reverse_table h.right)).eq
  intro i
  rw [List.reverse_reverse,List.finRange_succ,table_cons]
  simp only [table,List.ofFn_eq_map,List.map_map,Function.comp_def]

theorem stages (h : PT R x (fun i => (p i).input)) (ht : PT R x (fun i => ratField (δ i))) :
    PT R x (fun i => table (fun j => (guardStage ((p i).stage j) (δ i)).input)
      (List.finRange (n i+1))) := by
  let ls := fun i => List.finRange (n i+1)
  let ix := fun j : StepIndex ls => j.1
  have ho := ordered h
  have z := ho.localInput
  exact ho.tabulate _ (guardPT (b := fun j => (p (ix j)).stage (record ls j))
    z.left (z.right.comp (ht.pull ix)))

theorem names (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (p i).edge (p i).order.data) := by
  unfold Plan.input at h
  have z := h.left
  unfold Stage.input Stage.entry at z
  exact z.tabulate _ z.localInput.left.left

end IntervalSums.Machine.JointLP
