/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTreeWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the complete signed tree scan

We first stably sort the actual production list. At every suffix the
remaining rules include all rules at lower states. The semantic theorem
for scan therefore bounds all table entries by valid subtrees.
-/
namespace IntervalSums.Machine.TreeDP
open Flow

theorem closed_drop {S T : Type} (G : System S T) {l : List T} (hd : G.Descending l)
    (hc : G.ClosedBelow l) (k : Nat) : G.ClosedBelow (l.drop k) := by
  induction k generalizing l with
  | zero => exact hc
  | succ k ih =>
    cases l with
    | nil => exact hc
    | cons t l => exact ih (List.pairwise_cons.mp hd).2 (hc.tail hd)

namespace Data
variable {S T : Type} (d : Data S T)
def ordered := d.G.ordered d.rules
def answerCell := view d.message (d.scan d.ordered).answer

theorem ordered_le {n : Nat} (h : d.Bounded n) (k : Nat) :
    (d.store (d.scan (d.ordered.drop k))).length ≤ storeSize d.size n := by
  have hd := d.G.ordered_descending d.rules
  have hc : d.G.ClosedBelow d.ordered :=
    fun _ _ u _ => List.mem_mergeSort.mpr (d.complete u)
  exact d.store_le h _ (List.Pairwise.drop hd) (closed_drop d.G hd hc k)

theorem best : System.Best d.price d.G.Accepted (d.scan d.ordered).answer := by
  letI := d.eq
  letI := d.root
  exact (d.G.solve_good d.price d.rules d.complete).2
end Data

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape} {U V : ι → Type}
    {d : (i : ι) → Data (U i) (V i)}

theorem store_bound {s : ι → Nat} (h : Bound R s) (g : Bound R n) :
    Bound R (fun i => Data.storeSize (s i) (n i)) := by
  have c := ((g.mul h).scale 9).inc 18
  have row := ((h.scale 2).inc 1).add c
  exact (((h.mul ((row.scale 2).inc 1)).scale 2).inc 1).add c

theorem initial_pt (h : PT R x (fun i => (d i).input)) :
    PT R x (fun i => (d i).store ((d i).scan [])) := by
  have ls := h.left
  have z := ls.localInput
  have ht := ls.tabulate (fun i v => Frame.encode ((d i).key v) (encode none))
    (z.left.pair (PT.const z.input (encode none)))
  exact ht.pair (PT.const h.input (encode none))

theorem solve_pt (h : PT R x (fun i => (d i).input)) (hn : Bound R n)
    (hb : ∀ i, (d i).Bounded (n i)) :
    PT R x (fun i => encode (d i).answerCell) := by
  let l := fun i => (d i).ordered
  have hs : PT R x (fun i => table (d i).rule (l i)) := h.right.sort
  let s := fun (i : ι) (ts : List (V i)) => (d i).store ((d i).scan ts)
  have he : Short (fun j : Back l => R j.1) (fun j => s j.1 (suffix l j)) := by
    apply ((store_bound h.output hn).pull (fun j : Back l => j.1)).mono
    intro j
    simp only [suffix,List.take_reverse,List.reverse_reverse]
    exact (d j.1).ordered_le (hb j.1) _
  have hc : Short (fun j : Back l => R j.1)
      (fun j => (d j.1).rule (current l j)) := hs.reverseTable.localInput.left.output
  have z := PT.id (hc.pair he)
  have step := insert_pt (d := fun j : Back l => d j.1)
    (t := current l) (a := fun j => (d j.1).scan (suffix l j)) z.left z.right
  exact (hs.foldRight s (initial_pt h) step).right

theorem tapes (d : (i : ι) → Data (U i) (V i))
    (hb : ∀ i, (d i).Bounded (n i)) :
    ∃ (p : SumProgram.Prog) (k : Nat), ∀ i,
      let a := d i
      let tm := Multitape.compile p.machine
      let src := Multitape.setup (p.start,SumProgram.streams a.input [])
      let t := (a.size+n i+2)^k
      (System.Best a.price a.G.Accepted (a.scan a.ordered).answer) ∧
      ∃ j ≤ t, ∃ q, tm.Halts j src
        (Multitape.setup (q,SumProgram.streams (encode a.answerCell) [])) ∧
        ∀ u ≤ j, ∀ b, tm.run u src = some b →
          Multitape.space b.2 ≤ a.size + 4*t + 4 := by
  let b := Bound.base (fun i => (d i).size+n i)
  have hx : Short (fun i => (d i).size+n i) (fun i => (d i).input) :=
    b.mono (fun _ => Nat.le_add_right _ _)
  have hn := b.mono (g := n) (fun _ => Nat.le_add_left _ _)
  obtain ⟨p,k,h⟩ := (solve_pt (PT.id hx) hn hb).tapes
  exact ⟨p,k,fun i => ⟨(d i).best,h i⟩⟩

end IntervalSums.Machine.TreeDP
