/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating a row of the reader product

For a fixed state, retain the productions with that source. A production
of arity zero, one or two gives respectively a singleton, one copy of
the paired state list, or its Cartesian square. Child addresses still
consist of names at this stage.
-/
namespace IntervalSums.Machine.ReaderData
open Named

def leaf (t : Rule) (q : Pair) : Term := (weights t.id q none none,none,none)
def one (t : Rule) (q a : Pair) : Term :=
  (weights t.id q none (some a),none,some (name (t.right.getD []) a))
def two (t : Rule) (q : Pair) (r : Pair × Pair) : Term :=
  (weights t.id q (some r.1) (some r.2),some (name (t.left.getD []) r.1),
    some (name (t.right.getD []) r.2))

def terms (qs : List Pair) (q : Pair) (t : Rule) : List Term :=
  if t.left.isSome then (qs ×ˢ qs).map (two t q)
  else if t.right.isSome then qs.map (one t q)
  else [leaf t q]

def generate (ts : List Rule) (qs : List Pair) (i : Index) :=
  ts.flatMap fun t => if t.src == i.1.1 then terms qs i.2 t else []

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {qs : ι → List Pair} {q a : ι → Pair}
    {t : ι → Rule} {b : ι → Pair × Pair}

theorem leaf_pt (ht : PT R x (fun i => rule (t i))) (hq : PT R x (fun i => pair (q i))) :
    PT R x (fun i => entry (leaf (t i) (q i))) :=
  (weights_pt (a := fun _ => none) (b := fun _ => none) ht.left hq
    (PT.const ht.input _) (PT.const ht.input _)).pair (PT.const ht.input (Frame.encode (child none) (child none)))

theorem one_pt (ht : PT R x (fun i => rule (t i))) (hq : PT R x (fun i => pair (q i)))
    (ha : PT R x (fun i => pair (a i))) :
    PT R x (fun i => entry (one (t i) (q i) (a i))) :=
  (weights_pt (a := fun _ => none) ht.left hq (PT.const ht.input _) (names_pt ha)).pair
    ((PT.const ht.input (child none)).pair (some_pt (name_pt ht.right.right.right.right ha)))

theorem two_pt (ht : PT R x (fun i => rule (t i))) (hq : PT R x (fun i => pair (q i)))
    (hb : PT R x (fun i => pairKey pair pair (b i))) :
    PT R x (fun i => entry (two (t i) (q i) (b i))) :=
  (weights_pt ht.left hq (names_pt hb.left) (names_pt hb.right)).pair
    ((some_pt (name_pt ht.right.right.left.right hb.left)).pair
      (some_pt (name_pt ht.right.right.right.right hb.right)))

theorem terms_pt (ht : PT R x (fun i => rule (t i))) (hq : PT R x (fun i => pair (q i)))
    (hs : PT R x (fun i => table pair (qs i))) :
    PT R x (fun i => table entry (terms (qs i) (q i) (t i))) := by
  let first := fun j : StepIndex qs => j.1
  have z := hs.localInput
  have h1 := hs.mapTable (f := entry) (fun i => one (t i) (q i))
    (one_pt (z.right.comp (ht.pull first)) (z.right.comp (hq.pull first)) z.left)
  have hp := hs.product hs
  let fst := fun j : StepIndex (fun i => qs i ×ˢ qs i) => j.1
  have y := hp.localInput
  have h2 := hp.mapTable (f := entry) (fun i => two (t i) (q i))
    (two_pt (y.right.comp (ht.pull fst)) (y.right.comp (hq.pull fst)) y.left)
  have result := ht.right.right.left.left.ite h2
    (ht.right.right.right.left.ite h1 (leaf_pt ht hq).singleRow)
  apply result.eq
  intro i
  simp only [terms]
  split <;> first | rfl | split <;> rfl

theorem generate_pt {ts : ι → List Rule} {v : ι → Index}
    (ht : PT R x (fun i => table rule (ts i)))
    (hs : PT R x (fun i => table pair (qs i))) (hi : PT R x (fun i => index (v i))) :
    PT R x (fun i => table entry (generate (ts i) (qs i) (v i))) := by
  let fst := fun j : StepIndex ts => j.1
  have z := ht.localInput
  have a := z.right.comp (hi.pull fst)
  have b := z.left.right.left.same a.left.left
  have hc := terms_pt z.left a.right (z.right.comp (hs.pull fst))
  apply ht.bindTable (fun i t => if t.src == (v i).1.1 then terms (qs i) (v i).2 t else [])
  exact (b.ite hc (PT.const b.input [])).eq (fun j => by
    simp only [id_eq]
    split <;> rfl)

end IntervalSums.Machine.ReaderData
