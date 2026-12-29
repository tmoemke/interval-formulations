/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCommonGenerate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the product states and rules on a tape

The states join two unrestricted endpoints to each original state.
A rule lists every compatible chain starting at the first endpoint.
No separate values for candidate chains are supplied to the program.
-/

namespace IntervalSums.Machine.Common
open CutCommonWord Path.Counter
variable {r : Nat} {ι : Type} {R : ι → Nat} {x : ι → Tape} {d : ι → Data}
    {u : (i : ι) → (d i).V} {t : (i : ι) → (d i).T}

theorem statesPT (h : PT R x (fun i => (d i).input)) :
    PT R x (fun i => table (d i).productState (d i).allStates.data) := by
  unfold Data.input Data.graph Data.nodes at h
  have v := h.left.left
  have s := product_pt h.right.left (product_pt v v)
  have z := s.localInput.left
  unfold pairKey Data.stateRow Data.node at z
  have key := z.left.left.pair (z.right.left.left.pair z.right.right.left)
  have flag := both (both z.left.right z.right.left.right.left) z.right.right.right.right
  exact s.tabulate _ (key.pair flag)

theorem rulesFromPT (hg : PT R x (fun i => (d i).graph))
    (hu : PT R x (fun i => (d i).vertex (u i)))
    (ht : PT R x (fun i => (d i).ruleRow (t i)))
    (hl : ∀ i, ((d i).G.parts (t i)).length ≤ r) :
    PT R x (fun i => table (fun p => (d i).productRule ⟨t i,u i,p⟩)
      ((d i).plans ((d i).G.parts (t i)) (u i))) := by
  unfold Data.ruleRow at ht
  have h := generate r hg hu ht.right.right hl
  let l := fun i => (d i).plans ((d i).G.parts (t i)) (u i)
  let idx := fun j : StepIndex l => j.1
  unfold Data.paths Data.row at h
  have z := h.localInput
  have rule := z.right.comp (ht.left.pull idx)
  have key := (z.right.comp (ht.right.left.pull idx)).pair
    ((z.right.comp (hu.pull idx)).pair z.left.left)
  exact h.tabulate _ (rule.pair (key.pair z.left.right))


theorem rulesOfPT (hg : PT R x (fun i => (d i).graph))
    (ht : PT R x (fun i => (d i).ruleRow (t i)))
    (hl : ∀ i, ((d i).G.parts (t i)).length ≤ r) :
    PT R x (fun i => table (fun p => (d i).productRule ⟨t i,p⟩)
      ((d i).vs.data.sigma (fun u => (d i).plans ((d i).G.parts (t i)) u))) := by
  have g := hg
  unfold Data.graph Data.nodes at g
  let l := fun i => (d i).vs.data
  let idx := fun j : StepIndex l => j.1
  have z := g.left.localInput
  have v := z.left
  unfold Data.node at v
  have body := rulesFromPT (d := fun j => d (idx j)) (t := fun j => t (idx j)) (u := record l)
    (z.right.comp (hg.pull idx)) v.left (z.right.comp (ht.pull idx)) (fun j => hl _)
  exact g.left.sigmaTable (D := fun i u => Plan (d i).H ((d i).G.parts (t i)) u)
    (fun i p => (d i).productRule ⟨t i,p⟩) _ body

theorem rulesPT (h : PT R x (fun i => (d i).input))
    (hl : ∀ i t, ((d i).G.parts t).length ≤ r) :
    PT R x (fun i => table (d i).productRule (d i).allRules.data) := by
  unfold Data.input at h
  let l := fun i => (d i).ts.data
  let idx := fun j : StepIndex l => j.1
  have z := h.right.right.localInput
  have body := rulesOfPT (d := fun j => d (idx j)) (t := record l)
    (z.right.comp (h.left.pull idx)) z.left (fun j => hl _ _)
  exact h.right.right.sigmaTable
    (D := fun i t => Σ u : (d i).V, Plan (d i).H ((d i).G.parts t) u)
    (fun i => (d i).productRule)
    (fun i t => (d i).vs.data.sigma fun u => (d i).plans ((d i).G.parts t) u) body

theorem pt (h : PT R x (fun i => (d i).input)) (hl : ∀ i t, ((d i).G.parts t).length ≤ r) :
    PT R x (fun i => (d i).output) :=
  (statesPT h).pair (rulesPT h hl)

open SumProgram Multitape

theorem tapes (d : ι → Data) (hl : ∀ i t, ((d i).G.parts t).length ≤ r) :
    ∃ (q : Prog) (k : Nat), ∀ i,
      let w := (d i).input
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let T := (w.length+2)^k
      ∃ j ≤ T, ∃ v, tm.Halts j src (setup (v,streams (d i).output [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          space b.2 ≤ w.length + 4*T + 4 :=
  (pt (d := d) (PT.id (Bound.base (fun i => (d i).input.length))) hl).tapes

end IntervalSums.Machine.Common
