/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdState
public import IntervalSums.MachineScaleAll

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ordinary transition and endpoint data

Every physical position has one transition table indexed successively
by the first state, the letter and the last state. Contributions use
the same position and letter orders. Initial and final predicates have
separate tables indexed by the state names.
-/

namespace IntervalSums.Machine.OrdPT
open Enumerate (Input)

open ScalePT

variable {n : ℕ} {S A I Z : Type}
    (P : Instance n A S I Z) (X : Fin n → A → ℕ) (e : S → Tape) (f : A → Tape)
    (ss : Input S) (as : Input A)

noncomputable def ends :=
  Frame.encode (assoc e (fun s => [bit (P.initial s)]) ss.data)
    (assoc e (fun s => [bit (P.final s)]) ss.data)

noncomputable def transitions :=
  table (fun j => assoc e (fun s => assoc f (fun a =>
    assoc e (fun t => [bit (P.transition j s a t)]) ss.data) as.data) ss.data) (List.finRange n)

def increments :=
  table (fun j => assoc f (fun a => field (X j a)) as.data) (List.finRange n)

end IntervalSums.Machine.OrdPT

namespace IntervalSums.Machine
open Catalog Ordinary

variable {ι : Type} {R n H D : ι → ℕ} {x y : ι → Tape}
    {A S : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → State (n i) (H i) (D i) (S i)}
    {m : (i : ι) → Move (n i) (A i)}
    {b : (i : ι) → Flow.Branch (S i)}
open Enumerate (Input)
open OrdPT ScalePT

variable {I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {d : ι → ℚ}
    {ss : (i : ι) → Input (S i)} {as : (i : ι) → Input (A i)}
    {j : (i : ι) → Fin (n i)} {a : (i : ι) → A i}
    {v u : (i : ι) → State (n i) (H i) (D i) (S i)}

theorem PT.ordAt {Y : ι → Type} {name : (i : ι) → Y i → Tape}
    {values : (i : ι) → Y i → Tape} {ys : (i : ι) → Input (Y i)}
    {t : (i : ι) → Y i}
    (h : PT R x (fun i => assoc (name i) (values i) (ys i).data))
    (ht : PT R x (fun i => name i (t i))) (hn : ∀ i, Function.Injective (name i)) :
    PT R x (fun i => values i (t i)) :=
  h.lookup ht (fun i _ g => hn i g) (fun i => (ys i).nodup) (fun i => (ys i).complete _)

theorem PT.ordPos {values : (i : ι) → Fin (n i) → Tape}
    (h : PT R x (fun i => table (values i) (List.finRange (n i))))
    (hj : PT R x (fun i => ticks (j i).val)) :
    PT R x (fun i => values i (j i)) :=
  h.nth hj (fun i => by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (j i).isLt),
      List.getElem_finRange]
    rfl)

theorem PT.ordTransition {w z : (i : ι) → S i}
    (h : PT R x (fun i => transitions (P i) (e i) (f i) (ss i) (as i)))
    (he : ∀ i, Function.Injective (e i)) (hf : ∀ i, Function.Injective (f i))
    (hj : PT R x (fun i => ticks (j i).val)) (ha : PT R x (fun i => f i (a i)))
    (hw : PT R x (fun i => e i (w i))) (hz : PT R x (fun i => e i (z i))) :
    PT R x (fun i => [bit ((P i).transition (j i) (w i) (a i) (z i))]) := by
  unfold transitions at h
  exact (((h.ordPos hj).ordAt hw he).ordAt ha hf).ordAt hz he

theorem PT.ordIncrement (h : PT R x (fun i => increments (X i) (f i) (as i)))
    (hf : ∀ i, Function.Injective (f i)) (hj : PT R x (fun i => ticks (j i).val))
    (ha : PT R x (fun i => f i (a i))) :
    PT R x (fun i => field (X i (j i) (a i))) := by
  unfold increments at h
  exact (h.ordPos hj).ordAt ha hf

theorem PT.ordRoot (he : ∀ i, Function.Injective (e i))
    (h : PT R x (fun i => ends (P i) (e i) (ss i)))
    (hn : PT R x (fun i => field (n i))) (hh : PT R x (fun i => field (H i)))
    (hs : PT R x (fun i => state (e i) (s i))) :
    PT R x (fun i => [bit ((Ordinary.grammar (P i) (X i) (d i) (H i) (D i)).root (s i))]) := by
  unfold ends at h
  have zero : PT R x (fun _ => field 0) := PT.const h.input _
  have one : PT R x (fun _ => field 1) := PT.const h.input _
  have a := (hs.ordLevel.countNat.decNatEq (hh.addNat one)).truth
  have b := (hs.ordLo.countNat.decNatEq zero).truth
  have c := (hs.ordHi.countNat.decNatEq hn).truth
  have z := (h.left.ordAt hs.ordFirst he).andBit (h.right.ordAt hs.ordLast he)
  exact (a.andBit (b.andBit (c.andBit z))).iffBit (fun i => by
    simp only [Ordinary.grammar,Fin.ext_iff,Fin.val_zero,Fin.val_last])

end IntervalSums.Machine
