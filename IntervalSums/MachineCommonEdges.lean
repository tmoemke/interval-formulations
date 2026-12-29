/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCommonData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing matching arcs and prefixing an emitted part on tape
-/

namespace IntervalSums.Machine.Common
open CutCommonWord
variable {ι : Type} {R : ι → Nat} {x y : ι → Tape} {d : ι → Data}
    {u : (i : ι) → (d i).V} {a : (i : ι) → (d i).A}
    {ps : (i : ι) → List ((d i).S ⊕ (d i).A)}

theorem both {b c : ι → Bool} (hb : PT R x (fun i => [b i]))
    (hc : PT R x (fun i => [c i])) : PT R x (fun i => [b i && c i]) := by
  apply (hb.ite hc (PT.const hb.input [false])).eq
  intro i
  cases b i <;> rfl

theorem filterTable {A : ι → Type} {e : (i : ι) → A i → Tape}
    {l : (i : ι) → List (A i)} (h : PT R x (fun i => table (e i) (l i)))
    (f : (i : ι) → A i → Bool)
    (test : PT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (e j.1 (record l j)) (x j.1))
      (fun j => [f j.1 (record l j)])) :
    PT R x (fun i => table (e i) ((l i).filter (f i))) := by
  have item := h.localInput.left
  have out := test.ite (item.pair (PT.const test.input [])) (PT.const test.input [])
  apply (h.collect (fun i a => if f i a then Frame.encode (e i a) [] else []) out).eq
  intro i
  induction l i with
  | nil => rfl
  | cons u l ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    split <;> simp [frame_append]

theorem matchingPT (hg : PT R x (fun i => (d i).graph))
    (hu : PT R x (fun i => (d i).vertex (u i)))
    (ha : PT R x (fun i => (d i).label (a i))) :
    PT R x (fun i => table (fun e => (d i).edge e.val) ((d i).matching (u i) (a i))) := by
  unfold Data.graph Data.edges at hg
  let idx := fun j : StepIndex (fun i => (d i).es.data) => j.1
  have z := hg.right.localInput
  have row := z.left
  unfold Data.edge at row
  have h := both (row.right.left.same (z.right.comp (hu.pull idx)))
    (row.right.right.right.same (z.right.comp (ha.pull idx)))
  apply (filterTable hg.right (fun i => (d i).matchesArc (u i) (a i)) h).eq
  intro i
  rw [← Data.matching_map,table,List.map_map]
  rfl

theorem prefixPT (hw : PT R x y) (h : PT R x (fun i => (d i).paths (ps i) (u i))) :
    PT R x (fun i => table (fun p =>
      Frame.encode ((d i).vertex (endAt (d i).H (ps i) (u i) p))
        (Frame.encode (y i) (table (d i).emitted (emit (d i).H (ps i) (u i) p))))
      ((d i).plans (ps i) (u i))) := by
  unfold Data.paths Data.row at h
  let idx := fun j : StepIndex (fun i => (d i).plans (ps i) (u i)) => j.1
  have z := h.localInput
  exact h.tabulate _ (z.left.left.pair ((z.right.comp (hw.pull idx)).pair z.left.right))

end IntervalSums.Machine.Common
