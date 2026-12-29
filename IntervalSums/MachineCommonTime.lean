/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCommonProof

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single program for each fixed arity bound

The program is chosen before the grammar, graph, their underlying
types, the names and both input orders. To remove the family index
we use all realizable pairs of tapes as one family of instances.
-/

namespace IntervalSums.Machine.Common
open SumProgram Multitape

theorem uniform (r : Nat) :
    ∃ (q : Prog) (k : Nat), ∀ d : Data, (∀ t, (d.G.parts t).length ≤ r) →
      let w := d.input
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let T := (w.length+2)^k
      ∃ j ≤ T, ∃ v, tm.Halts j src (setup (v,streams d.output [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          space b.2 ≤ w.length + 4*T + 4 := by
  let I := {p : Tape × Tape // ∃ d : Data, d.input = p.1 ∧ d.output = p.2 ∧
    ∀ t, (d.G.parts t).length ≤ r}
  let D : I → Data := fun i => Classical.choose i.property
  have hd (i : I) : (D i).input = i.val.1 ∧ (D i).output = i.val.2 ∧
      ∀ t, ((D i).G.parts t).length ≤ r := Classical.choose_spec i.property
  obtain ⟨q,k,hq⟩ := tapes D (fun i => (hd i).2.2)
  refine ⟨q,k,fun d hl => ?_⟩
  let i : I := ⟨(d.input,d.output),d,rfl,rfl,hl⟩
  have h := hq i
  rw [(hd i).1,(hd i).2.1] at h
  exact h

end IntervalSums.Machine.Common
