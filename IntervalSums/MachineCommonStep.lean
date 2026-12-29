/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCommonEdges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One more part of a product rule

The same suffix program is invoked at all possible exits of a child
and at all possible targets of a matching letter. The control does
not need to know the identities of the vertices, states or letters.
-/

namespace IntervalSums.Machine.Common
open CutCommonWord

def Generate (r : Nat) : Prop :=
  ∀ {ι : Type} {R : ι → Nat} {x : ι → Tape} {d : ι → Data}
    {u : (i : ι) → (d i).V} {ps : (i : ι) → List ((d i).S ⊕ (d i).A)},
    PT R x (fun i => (d i).graph) →
    PT R x (fun i => (d i).vertex (u i)) →
    PT R x (fun i => table (d i).part (ps i)) →
    (∀ i, (ps i).length ≤ r) →
    PT R x (fun i => (d i).paths (ps i) (u i))

variable {r : Nat} {ι : Type} {R : ι → Nat} {x : ι → Tape} {d : ι → Data}
    {u : (i : ι) → (d i).V} {ps : (i : ι) → List ((d i).S ⊕ (d i).A)}

theorem childPT (ih : Generate r)
    (hg : PT R x (fun i => (d i).graph))
    (hu : PT R x (fun i => (d i).vertex (u i)))
    (hp : PT R x (fun i => table (d i).part (ps i))) (hl : ∀ i, (ps i).length ≤ r)
    {s : (i : ι) → (d i).S} (hs : PT R x (fun i => (d i).state (s i))) :
    PT R x (fun i => (d i).paths (.inl (s i) :: ps i) (u i)) := by
  have g := hg
  unfold Data.graph Data.nodes at g
  let l := fun i => (d i).vs.data
  let idx := fun j : StepIndex l => j.1
  have z := g.left.localInput
  have v := z.left
  unfold Data.node at v
  have tail := ih (d := fun j => d (idx j)) (u := record l)
    (ps := fun j => ps (idx j)) (z.right.comp (hg.pull idx)) v.left
    (z.right.comp (hp.pull idx)) (fun j => hl _)
  have st := (z.right.comp (hs.pull idx)).pair ((z.right.comp (hu.pull idx)).pair v.left)
  have head := (PT.const z.input [false]).pair st
  exact g.left.sigmaTable (D := fun i v => Plan (d i).H (ps i) v)
    (fun i => (d i).row (.inl (s i) :: ps i) (u i))
    (fun i v => (d i).plans (ps i) v) (prefixPT head tail)

theorem letterPT (ih : Generate r)
    (hg : PT R x (fun i => (d i).graph))
    (hu : PT R x (fun i => (d i).vertex (u i)))
    (hp : PT R x (fun i => table (d i).part (ps i))) (hl : ∀ i, (ps i).length ≤ r)
    {a : (i : ι) → (d i).A} (ha : PT R x (fun i => (d i).label (a i))) :
    PT R x (fun i => (d i).paths (.inr (a i) :: ps i) (u i)) := by
  have g := matchingPT hg hu ha
  let l := fun i => (d i).matching (u i) (a i)
  let idx := fun j : StepIndex l => j.1
  have z := g.localInput
  have e := z.left
  unfold Data.edge at e
  have tail := ih (d := fun j => d (idx j))
    (u := fun j => (d (idx j)).H.dst (record l j).val)
    (ps := fun j => ps (idx j)) (z.right.comp (hg.pull idx)) e.right.right.left
    (z.right.comp (hp.pull idx)) (fun j => hl _)
  have head := (PT.const z.input [true]).pair e.left
  exact g.sigmaTable (D := fun i (e : {e // (d i).H.src e = u i ∧ (d i).H.label e = a i}) =>
    Plan (d i).H (ps i) ((d i).H.dst e.val))
    (fun i => (d i).row (.inr (a i) :: ps i) (u i))
    (fun i e => (d i).plans (ps i) ((d i).H.dst e.val)) (prefixPT head tail)

end IntervalSums.Machine.Common
