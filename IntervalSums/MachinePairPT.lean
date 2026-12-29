/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePoly

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Products and branching in polynomial tape time

Both operands start from the same argument. Duplication and protection
of inactive data are paid for even when the operand programs use all
four stacks. Branches may have different validity conditions.
-/
namespace IntervalSums.Machine
open SumProgram
variable {ι : Type} {R t a b : ι → Nat} {x y z u : ι → Tape}

theorem Bound.keep (ht : Bound R t) (ha : Bound R a) (hb : Bound R b) :
    Bound R (fun i => Keep.cost (t i) (a i) (b i)) :=
  ((ht.scale 4).add ((ha.add hb).scale 3)).inc 6

theorem PT.both (h : PT R x y) (g : PT R x z) :
    ∃ (p : Prog) (t : ι → Nat), Bound R t ∧ ∀ i, Runs p (t i) (x i) [] (y i) (z i) := by
  obtain ⟨p,t,ht,hp⟩ := h.run
  obtain ⟨q,v,hv,hq⟩ := g.run
  refine ⟨SumProgram.seq (SumProgram.seq Pipe.dup (Keep.program p)) (rev (Keep.program q)),_,
    ((((h.input.scale 2).inc 2).add (ht.keep h.input h.output)).inc 1).add
      (hv.keep g.input g.output), fun i => ?_⟩
  exact ((Pipe.dup_run (x i)).seq (Keep.run (hp i) (x i))).seq (Keep.run (hq i) (y i)).rev

theorem PT.binary (h : PT R x y) (g : PT R x z) (p : Prog)
    (ht : Bound R t) (hp : ∀ i, Runs p (t i) (y i) (z i) (u i) []) : PT R x u := by
  obtain ⟨q,v,hv,hq⟩ := h.both g
  exact ⟨h.input,SumProgram.seq q p,_,(hv.inc 1).add ht,fun i => (hq i).seq (hp i)⟩

theorem PT.append (h : PT R x y) (g : PT R x z) :
    PT R x (fun i => y i ++ z i) := by
  apply h.binary g (SumProgram.seq Pipe.shift (rev Pipe.shift))
    (((h.output.scale 2).inc 2).add (((h.output.add g.output).scale 2).inc 1))
  intro i
  rw [← List.length_append]
  exact (Pipe.shift_run (y i) (z i)).seq (Pipe.send_run _).rev

theorem PT.pair (h : PT R x y) (g : PT R x z) :
    PT R x (fun i => Frame.encode (y i) (z i)) := by
  apply h.binary g (SumProgram.seq Pipe.pack (rev Pipe.shift))
    (((h.output.scale 3).inc 2).add (((((h.output.scale 2).inc 1).add g.output).scale 2).inc 1))
  intro i
  rw [← Frame.length_encode]
  exact (Pipe.pack_run (y i) (z i)).seq (Pipe.send_run _).rev

theorem PT.left (h : PT R x (fun i => Frame.encode (y i) (z i))) : PT R x y := by
  have hs : Short R z := h.output.mono (by intro i; rw [Frame.length_encode]; omega)
  apply h.comp
  exact ⟨h.output,SumProgram.seq Load.program (rev Pipe.wipe),_,
    ((h.output.scale 2).inc 1).add ((hs.scale 2).inc 1),
    fun i => (Load.run (y i) (z i)).seq (Pipe.wipe_run (z i) (y i)).rev⟩

theorem PT.right (h : PT R x (fun i => Frame.encode (y i) (z i))) : PT R x z := by
  have hs : Short R y := h.output.mono (by intro i; rw [Frame.length_encode]; omega)
  have he : Short R z := h.output.mono (by intro i; rw [Frame.length_encode]; omega)
  apply h.comp
  exact ⟨h.output,SumProgram.seq (SumProgram.seq Load.program Pipe.wipe) (rev Pipe.shift),_,
    ((((h.output.scale 2).inc 1).add ((hs.scale 2).inc 1)).inc 1).add ((he.scale 2).inc 1),
    fun i => ((Load.run (y i) (z i)).seq (Pipe.wipe_run _ _)).seq (Pipe.send_run _).rev⟩

theorem PT.split {b : ι → Bool} (h : PT R x (fun i => [b i]))
    (hf : PT (fun j : {i // b i = false} => R j) (fun j => x j) (fun j => y j))
    (ht : PT (fun j : {i // b i = true} => R j) (fun j => x j) (fun j => y j)) :
    PT R x y := by
  obtain ⟨p,_,⟨d,hp⟩,h1⟩ := hf.run
  obtain ⟨q,_,⟨e,hq⟩,h2⟩ := ht.run
  have hr := h.append (PT.id h.input)
  apply hr.comp
  have hu := (Bound.base R).inc 2
  refine ⟨hr.output,branch p q,_,((hu.pow d).add (hu.pow e)).inc 1, fun i => ?_⟩
  apply choose (b i)
  cases v : b i with
  | false =>
    let j : {i // b i = false} := ⟨i,v⟩
    exact (h1 j).mono (Nat.le_trans (hp j) (Nat.le_add_right _ _))
  | true =>
    let j : {i // b i = true} := ⟨i,v⟩
    exact (h2 j).mono (Nat.le_trans (hq j) (Nat.le_add_left _ _))

theorem PT.ite {b : ι → Bool} (h : PT R x (fun i => [b i]))
    (ht : PT R x y) (hf : PT R x z) : PT R x (fun i => if b i then y i else z i) := by
  apply h.split
  · exact (hf.pull Subtype.val).eq (fun j => by simp [j.property])
  · exact (ht.pull Subtype.val).eq (fun j => by simp [j.property])

end IntervalSums.Machine
