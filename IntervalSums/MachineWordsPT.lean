/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsRows
public import IntervalSums.MachineMapPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating every decoded candidate with a uniform polynomial bound

Only the dimensions are used. The four-tape machine enumerates all words,
runs the same reader on each, discards any unused padding and separates
the resulting records. The total running time is polynomial in the
dimensions and the number of candidate strings. Both valid and invalid
words are decoded. Equal rows in different positions remain distinct
records in the output.
-/
namespace IntervalSums.Machine
open SumProgram CutCode

variable {ι : Type} {R w n j b : ι → Nat} {x y : ι → Tape}

theorem Short.unary (hn : Bound R n) : Short R (fun i => unary (n i)) := by
  simpa only [Short,length_unary] using hn.inc 1

theorem PT.unary_bound (h : PT R x (fun i => unary (n i))) : Bound R n :=
  h.output.mono (by intro i; rw [length_unary]; omega)

namespace Words

theorem pt (hn : PT R x (fun i => unary (n i))) (hp : Bound R (fun i => 2^(n i))) :
    PT R x (fun i => table id (bitStrings (n i))) := by
  have hb := hn.unary_bound
  have ht : Bound R (fun i => stackTime (n i)) := by
    apply ((hp.mul ((hb.scale 3).inc 7)).add hb).mono
    intro i
    rw [← stackTime_eq]
    omega
  have hl : Bound R (fun i => (output (n i)).length) := by
    simpa only [length_output] using hp.mul ((hb.scale 2).inc 1)
  apply hn.comp
  refine ⟨hn.output,SumProgram.seq program (rev Pipe.shift),_,
    (ht.inc 1).add ((hl.scale 2).inc 1),fun i => ?_⟩
  have h := run (n i) [] []
  rw [List.append_nil,List.append_nil] at h
  rw [table,List.map_id]
  exact h.seq (Pipe.send_run _).rev

namespace Decode

theorem cost_bound (hw : Bound R w) (hn : Bound R n) (hj : Bound R j) (hb : Bound R b) :
    Bound R (fun i => stackTime (w i) (n i) (j i) (b i)) := by
  have l := (hn.mul (hw.inc 2)).inc 1
  have a := (hw.inc 1).add ((hn.mul ((hw.scale 2).inc 3)).inc 1)
  have c := (((a.add (hw.inc 1)).add ((hj.mul ((l.scale 2).inc 3)).inc 1)).add (l.inc 1))
  have p := ((hn.mul (((hb.scale 3).add hw).inc 5)).add hb).inc 2
  have q := hn.mul ((hb.inc 1).add hw)
  exact (c.inc 1).add (((hj.mul p).inc 1).add ((hj.mul q).inc 1))

theorem pt (hw : PT R x (fun i => unary (w i))) (hn : PT R x (fun i => unary (n i)))
    (hj : PT R x (fun i => unary (j i))) (hy : PT R x y) :
    PT R x (fun i => Rows.bits (w i) (unpack (w i) (n i) (j i) (y i)).1) := by
  have input := hw.append (hn.append (hj.append hy))
  have t := cost_bound hw.unary_bound hn.unary_bound hj.unary_bound hy.output
  have l := hj.unary_bound.mul (hn.unary_bound.mul ((hy.output.inc 1).add hw.unary_bound))
  apply input.comp
  refine ⟨input.output,SumProgram.seq (SumProgram.seq program Pipe.wipe) (rev Pipe.shift),_,
    (((t.inc 1).add ((hy.output.scale 2).inc 1)).inc 1).add ((l.scale 2).inc 1),fun i => ?_⟩
  let a := unpack (w i) (n i) (j i) (y i)
  let z := Rows.bits (w i) a.1
  have h := ((run (w i) (n i) (j i) (y i).length (y i) (Nat.le_refl _)).seq
    (Pipe.wipe_run a.2 z)).seq (Pipe.send_run z).rev
  obtain ⟨h₁,h₂,_⟩ := Rows.unpack_run (w i) (n i) (j i) (y i).length (y i) [] (Nat.le_refl _)
  apply h.mono
  change a.2.length ≤ _ at h₁
  change z.length ≤ _ at h₂
  unfold Rows.rankLength at h₂
  omega

end Decode

theorem flat_table {α β : Type} (e : β → Tape) (f : α → β) (l : List α) :
    l.flatMap (fun a => Frame.encode (e (f a)) []) = table e (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,frame_append,List.nil_append,ih]
    rfl


/-- Run one decoder per word, recovering the shared header for every invocation. -/
theorem decoded_pt (hw : PT R x (fun i => unary (w i))) (hn : PT R x (fun i => unary (n i)))
    (hj : PT R x (fun i => unary (j i))) (hb : PT R x (fun i => unary (b i)))
    (hp : Bound R (fun i => 2^(b i))) :
    PT R x (fun i => table (Rows.bits (w i)) ((bitStrings (b i)).map fun a =>
      (unpack (w i) (n i) (j i) a).1)) := by
  let l := fun i => bitStrings (b i)
  let idx := fun s : StepIndex l => s.1
  let r := fun i a => (unpack (w i) (n i) (j i) a).1
  have ha : Short (fun s : StepIndex l => R s.1) (fun s => record l s) := by
    apply (hb.unary_bound.pull idx).mono
    intro s
    exact Nat.le_of_eq (word_length (record_mem l s))
  have z := PT.id (ha.pair (hw.input.pull idx))
  have d := Decode.pt (z.right.comp (hw.pull idx)) (z.right.comp (hn.pull idx))
    (z.right.comp (hj.pull idx)) z.left
  have h := (pt hb hp).collect (fun i a => Frame.encode (Rows.bits (w i) (r i a)) [])
    (d.pair (PT.const d.input []))
  exact h.eq (fun i => flat_table (Rows.bits (w i)) (r i) (l i))

variable {k m h K : ι → Nat}

theorem candidates_pt (hw : PT R x (fun i => unary (widthOf (k i))))
    (hn : PT R x (fun i => unary (h i+1))) (hj : PT R x (fun i => unary (2*K i)))
    (hb : PT R x (fun i => unary (2*K i * rankBits (k i) (m i) (h i))))
    (hp : Bound R (fun i => 2^(2*K i * rankBits (k i) (m i) (h i)))) :
    PT R x (fun i => table (Rows.bits (widthOf (k i))) (candidates (k i) (m i) (h i) (K i))) :=
  decoded_pt hw hn hj hb hp

end Words
end IntervalSums.Machine
