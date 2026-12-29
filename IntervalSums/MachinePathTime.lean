/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathPlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Polynomial time from named layered edges through the ordered path

All coefficients and exponents below are independent of the graph,
the sign and magnitude of its weights, and the number of layers.
Only the edge lists, names, local availability bits and weights occur
on the input tape.
-/
namespace IntervalSums.Machine.Path.Compile
variable {ι : Type} {R n m s d : ι → Nat}

theorem bit_bound (hm : Bound R m) (hd : Bound R d) (hn : Bound R n) :
    Bound R (fun i => Solve.bits (m i) (d i) (n i)) := by
  have g := ((hm.scale 2).add hd).inc 6
  have u := (Bound.const R 1).add (hn.mul g)
  exact ((((u.scale 4).inc 3).add (hm.scale 2)).inc 3)

theorem layer_bound (hs : Bound R s) (hm : Bound R m) :
    Bound R (fun i => Layer.budget (s i) (m i)) :=
  (hm.mul ((Bound.const R 15).add (hm.mul ((hs.scale 8).inc 1)))).mul
    ((hm.mul (Bound.const R 2)).inc 2)

theorem turn_bound (hs : Bound R s) (hm : Bound R m) :
    Bound R (fun i => Schedule.turn (s i) (m i)) := by
  have d := (hs.scale 12).inc 9
  have ha : Bound R (fun i => arithTime (s i)) :=
    ((((hs.scale 20).inc 100).add (d.canonical .add)).add (d.canonical .mul)).add d.compareRat
  have h₁ := ((hm.mul ((ha.scale 9).inc 2)).add (hs.scale 6)).inc 51
  have b := layer_bound hs hm
  have c := (b.scale 2).inc 1
  have l := hm.mul (hs.scale 2)
  have st := ((hm.mul (h₁.inc 2)).inc 1).add l
  have gather := ((b.mul ((l.scale 3).inc 3)).add l).inc 3
  have work := (((((c.add l).scale 2).inc 1).add gather).inc 1).add st
  exact ((c.scale 2).inc 2).add (work.keep (c.add l) l)

theorem decoder_bound (hs : Bound R s) (hn : Bound R n) :
    Bound R (fun i => Solve.decodeTime (s i) (n i)) := by
  have d := hs.scale 2
  have q := ((d.mul (d.scale 3)).add (d.scale 10)).inc 16
  have digit := ((((q.scale 7).add (d.scale 6)).inc 18).add (hs.scale 18)).inc 19
  have e := ((hn.mul (digit.inc 2)).inc 8).add (hn.mul ((hs.scale 2).inc 4))
  exact ((e.add (((hn.mul (hs.inc 1)).inc 1).scale 3)).add (hs.scale 10)).inc 100

theorem cost_bound (hm : Bound R m) (hs : Bound R s) (hn : Bound R n) :
    Bound R (fun i => Solve.stackTime (m i) (s i) (n i)) := by
  have c := ((layer_bound hs hm).scale 2).inc 1
  have l := hm.mul (hs.scale 2)
  have len := ((l.scale 2).inc 1).add (hn.mul ((c.scale 2).inc 1))
  have cost := ((len.scale 2).inc 1).add (hn.mul (turn_bound hs hm))
  have len' := ((len.scale 2).inc 1).add ((hn.mul (hs.inc 1)).inc 1)
  exact ((((len'.scale 2).inc 1).add (cost.keep len l)).inc 1).add (decoder_bound hs hn)

variable {x : ι → Tape} {V G : ι → Type} [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (V i)]
  {a : (i : ι) → Plan (V i) (G i) (n i)}

def Plan.spec {V G : Type} [DecidableEq G] [DecidableEq V] {n : Nat}
    (p : Plan V G n) (out : Tape) :=
  Solve.outputSpec p.src p.dst p.order p.allow p.reward out

/-- Uniform in all dimensions. The width estimate is taken from the edge
records themselves and is not supplied as a separate input. -/
theorem solve_pt (h : PT R x (fun i => (a i).input)) :
    ∃ out, PT R x out ∧ ∀ i, (a i).spec (out i) := by
  have hh := h
  unfold Plan.input at hh
  have he := hh.left
  unfold Stage.input at he
  have hm : Bound R (fun i => (a i).order.data.length + 1) := he.size.count_bound.inc 1
  have hn : Bound R (fun i => n i + 1) := by
    simpa only [Plan.rest_length] using hh.right.size.count_bound.inc 1
  have hs := bit_bound hm h.output hn
  have ht := cost_bound hm hs hn
  choose out hrun hout using fun i => (Solve.solve (a i).src (a i).dst (a i).order
    (a i).allow (a i).reward (a i).width_bound).2
  exact ⟨out,(compile_pt h).stream Solve.machine ht hrun,hout⟩

open SumProgram Multitape in
theorem tapes (p : (i : ι) → Plan (V i) (G i) (n i)) :
    ∃ (q : Prog) (k : Nat), ∀ i,
      let xs := (p i).input
      let tm := compile q.machine
      let src := setup (q.start,streams xs [])
      ∃ out, (p i).spec out ∧
        ∃ j ≤ (xs.length+2)^k, ∃ v, tm.Halts j src (setup (v,streams out [])) ∧
          ∀ a ≤ j, ∀ b, tm.run a src = some b →
            space b.2 ≤ xs.length + 4*(xs.length+2)^k + 4 := by
  obtain ⟨out,h,ho⟩ := solve_pt (a := p)
    (PT.id (Bound.base (fun i => (p i).input.length)))
  obtain ⟨q,k,hq⟩ := h.tapes
  exact ⟨q,k,fun i => ⟨out i,ho i,hq i⟩⟩

end IntervalSums.Machine.Path.Compile
