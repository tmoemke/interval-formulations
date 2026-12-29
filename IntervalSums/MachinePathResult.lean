/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The solver returns base arc names in order

The first output bit records feasibility. When it is one, the
remaining tape is a framed table containing one base arc name
per layer, including the dummy transition.
-/
namespace IntervalSums.Machine.Path.Counter
open CutLocal

variable {ι : Type} {R N B n : ι → Nat} {x : ι → Tape}
    {C G V : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (a : (i : ι) → Layout (V i) (G i) (C i) (N i) (B i) (n i))

variable [∀ i, DecidableEq (G i)]
theorem option_pt (h : PT R x (fun i => (a i).plan.input))
    (p : (i : ι) → Option (Fin (n i+1) → Edge (G i) (C i) (N i) (B i)))
    (hp : PT R x (fun i => match p i with
      | none => [false]
      | some q => Solve.answer (a i).names.order q)) :
    PT R x (fun i => match p i with
      | none => [false]
      | some q => true :: table (a i).edge (List.ofFn fun j => (q j).1)) := by
  have flag : PT R x (fun i => [(p i).isNone]) := by
    apply (hp.same (PT.const h.input [false])).eq
    intro i
    cases p i <;> simp [Solve.answer]
  apply flag.split
  · let idx := fun v : {i // (p i).isNone = false} => v.val
    have hex (v : {i // (p i).isNone = false}) : ∃ q, p (idx v) = some q :=
      Option.isSome_iff_exists.mp (by simp only [idx,← Option.not_isNone,v.property];rfl)
    choose q hq using hex
    have hm := project_pt (fun v => a (idx v)) (h.pull idx) (p := q)
      ((hp.pull idx).eq (fun v => by rw [hq]))
    exact ((PT.const hm.input [true]).append hm).eq (fun v => by
      have he : p v.val = some (q v) := hq v
      rw [he]
      rfl)
  · apply (PT.const (h.input.pull Subtype.val) [false]).eq
    intro v
    rw [Option.isNone_iff_eq_none.mp v.property]

end IntervalSums.Machine.Path.Counter
