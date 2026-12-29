/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathPower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating every expanded edge and both of its endpoint states

The input supplies the base edges, the number of coordinates, the
exact-prefix bound and the number of counter bits. The running time
is polynomial in the size of the expanded vertex set and in the costs
of supplying those four inputs.
-/
namespace IntervalSums.Machine.Path.Counter
open Enumerate (Input)
open CutGraph.Enumeration CutLocal Words.Lists

variable {ι : Type} {R n N B : ι → Nat} {x : ι → Tape}

theorem product_pt {A D : ι → Type} {l : (i : ι) → List (A i)} {r : (i : ι) → List (D i)}
    {e : (i : ι) → A i → Tape} {f : (i : ι) → D i → Tape}
    (h : PT R x (fun i => table (e i) (l i))) (g : PT R x (fun i => table (f i) (r i))) :
    PT R x (fun i => table (pairKey (e i) (f i)) ((l i).product (r i))) := by
  let idx := fun j : StepIndex l => j.1
  have b := h.localInput.right.comp (g.pull idx)
  have hc := b.tabulate (fun j v => Frame.encode (e (idx j) (Machine.record l j))
    (f (idx j) v)) (b.localInput.right.left.pair b.localInput.left)
  apply (h.collect (fun i u => table (fun v => Frame.encode (e i u) (f i v)) (r i)) hc).eq
  intro i
  rw [List.product,table_flatMap]
  simp only [table,List.map_map,Function.comp_def,pairKey]

theorem range_fin_pt (enc : Nat → Tape) (h : PT R x (fun i => table enc (List.range (n i)))) :
    PT R x (fun i => table (fun a : Fin (n i) => enc a.val) (List.finRange (n i))) := by
  apply h.eq
  intro i
  unfold table
  rw [← List.map_coe_finRange_eq_range,List.map_map]
  rfl

theorem alphabet_pt (hn : PT R x (fun i => ticks (N i))) (hb : PT R x (fun i => ticks (2^B i))) :
    PT R x (fun i => rows (alphabet (N i) (B i))) := by
  have hu : PT R x (fun i => ticks (N i+1)) :=
    (hn.append (PT.const hn.input (ticks 1))).eq (fun _ => ticks_append _ _)
  have he := range_pt hu
  have hf := he.tabulate (fun _ => field) he.localInput.left.countNat
  exact product_pt (range_fin_pt field hf) (range_fin_pt ticks (range_pt hb))

variable {C G : ι → Type} [∀ i, DecidableEq (C i)] {cs : (i : ι) → Input (C i)}
    {gs : (i : ι) → Input (G i)} {name : (i : ι) → G i → Tape}

def count (N B d : Nat) := ((N+1)*2^B)^d

theorem states_pt (hn : PT R x (fun i => ticks (N i))) (hb : PT R x (fun i => ticks (2^B i)))
    (hc : PT R x (fun i => ticks (cs i).data.length))
    (ht : Bound R (fun i => count (N i) (B i) (cs i).data.length)) :
    PT R x (fun i => table (stateName (cs i).data) (states (N i) (B i) (cs i).data)) := by
  have h := words_pt (alphabet_pt hn hb) hc (by intro i;rw [alphabet_length];positivity)
    (ht.mono (by intro i;rw [alphabet_length,count]))
  exact h.eq (fun i => by rw [table,state_names _ (cs i).nodup])

variable [∀ i, Fintype (C i)]

theorem edges_pt (hn : PT R x (fun i => ticks (N i))) (hb : PT R x (fun i => ticks (2^B i)))
    (hc : PT R x (fun i => ticks (cs i).data.length))
    (ht : Bound R (fun i => count (N i) (B i) (cs i).data.length))
    (hg : PT R x (fun i => table (name i) (gs i).data)) :
    PT R x (fun i => table (edgeName (name i) (cs i).data)
      (order (N i) (B i) (cs i) (gs i)).data) := by
  have hs := states_pt hn hb hc ht
  exact product_pt hg (product_pt hs hs)

theorem edges_from_bits [∀ i, Nonempty (C i)]
    (hn : PT R x (fun i => field (N i))) (hb : PT R x (fun i => field (B i)))
    (hc : PT R x (fun i => ticks (cs i).data.length))
    (ht : Bound R (fun i => count (N i) (B i) (cs i).data.length))
    (hg : PT R x (fun i => table (name i) (gs i).data)) :
    PT R x (fun i => table (edgeName (name i) (cs i).data)
      (order (N i) (B i) (cs i) (gs i)).data) := by
  have hp : Bound R (fun i => (N i+1)*2^B i) := by
    refine ht.mono (fun i => ?_)
    have hl : 1 ≤ (cs i).data.length := by
      rw [show (cs i).data.length = Fintype.card (C i) from (cs i).read.length]
      exact Fintype.card_pos
    exact Nat.le_self_pow (by omega) _
  have he : Bound R (fun i => 2^B i) :=
    hp.mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hz : Bound R N := hp.mono fun i =>
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hbits := hb.ticksNat (he.mono (fun _ => Nat.lt_two_pow_self.le))
  exact edges_pt (hn.ticksNat hz) (hbits.powTwo.ticksNat he) hc ht hg

end IntervalSums.Machine.Path.Counter
