/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapFire

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The finite control for saturated lists of states

One pass scans the Cartesian product of the current list and original
rules, checks each pair, extracts all child states and removes duplicate
names. The input and current frontier are the entire iteration state. -/
namespace IntervalSums.Adaptive.Cap.Book
open CutCommonWord Machine
open scoped Classical
noncomputable section

variable {ι : Type} {q n k : ι → ℕ} {x : ι → Tape} {S R A : ι → Type}
    {G : (i : ι) → Grammar (S i) (R i) (A i)}
    {L : (i : ι) → Layout (G i) (n i)} {P : (i : ι) → Config (n i)}
    {B : (i : ι) → Book (L i) (P i)}

theorem seed_pt (h : PT q x (fun i => (B i).input)) :
    PT q x (fun i => table (B i).node (B i).seed) := by
  have ht := h.right.right.left
  have z := ht.localInput.left
  exact ht.mapRows (f := fun i => (B i).node) (fun i s => (s,empty (P i)))
    (z.pair (PT.const z.input (wire (pack .zero))))

theorem children {ps : (i : ι) → List ((S i × Store (P i)) ⊕ A i)}
    (hp : PT q x (fun i => table (Listing.part (B i).node (B i).ak) (ps i))) :
    PT q x (fun i => table (B i).node ((ps i).filterMap Sum.getLeft?)) := by
  have g := hp.localInput.left.eq (z := fun j =>
    Frame.encode [(record ps j).isRight] (Sum.elim (B j.1).node (B j.1).ak (record ps j)))
      (by intro j; dsimp only; cases record ps j <;> rfl)
  apply hp.filterMapRows (fun _ => Sum.getLeft?)
  have emptyTape := PT.const g.input []
  apply (g.left.ite emptyTape (g.right.pair emptyTape)).eq
  intro j
  dsimp only
  cases record ps j <;> rfl

theorem sons_pt {ts : (i : ι) → List ((L i).Rule (P i))}
    (ht : PT q x (fun i => table (B i).col (ts i))) :
    PT q x (fun i => table (B i).node ((ts i).flatMap sons)) := by
  apply ht.bindRows (fun _ => sons)
  exact children (B := fun j : StepIndex ts => B j.1)
    ht.localInput.left.right.right.right

theorem step_pt (m : Moves) (h : PT q x (fun i => (B i).input))
    (hf : PT q x (fun i => table (B i).node ((B i).frontier (k i)))) :
    PT q x (fun i => table (B i).node ((B i).frontier (k i + 1))) := by
  have a := arcs_pt m h.left hf h.right.right.right
  have c := sons_pt a
  have next := (hf.append c).eq (z := fun i => table (B i).node
    ((B i).frontier (k i) ++ ((B i).arcs ((B i).frontier (k i))).flatMap sons))
    (by intro i; rw [table_append])
  exact next.dedupRows fun i => (B i).node_inj

theorem front_short (h : PT q x (fun i => (B i).input))
    (hpow : Bound q (fun i => 2 ^ bits (P i))) (k : ι → ℕ) :
    Short q (fun i => table (B i).node ((B i).frontier (k i))) := by
  have d : Bound q (fun i => bits (P i)) := hpow.mono (fun _ => Nat.lt_two_pow_self.le)
  have ss := h.right.left
  exact ((ss.size.count_bound.mul hpow).mul
    (((((ss.output.scale 2).add (d.scale 3)).inc 3).scale 2).inc 1)).mono
      (fun i => (B i).frontier_bound _)

theorem frontier_pt (m : Moves) (h : PT q x (fun i => (B i).input))
    (hpow : Bound q (fun i => 2 ^ bits (P i))) :
    PT q x (fun i => table (B i).node ((B i).frontier (B i).ss.data.length)) := by
  let st := fun i k => Frame.encode (B i).input (table (B i).node ((B i).frontier k))
  let J := (i : ι) × Fin (B i).ss.data.length
  let ix := fun j : J => j.1
  have short := front_short (h.pull ix) (hpow.pull ix) (fun j => j.2.val)
  have z := PT.id (Short.pair (h.output.pull ix) short)
  have g := step_pt m z.left z.right
  exact (h.right.left.size.iter st (h.pair (seed_pt h)) (z.left.pair g)).right

theorem output_pt (m : Moves) (h : PT q x (fun i => (B i).input))
    (hpow : Bound q (fun i => 2 ^ bits (P i))) :
    PT q x (fun i => (B i).output) := by
  have a := frontier_pt m h hpow
  exact a.pair ((seed_pt h).pair (arcs_pt m h.left a h.right.right.right))

end
end IntervalSums.Adaptive.Cap.Book
