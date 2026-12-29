/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTSum
public import IntervalSums.MachineLPCatalog

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Finite products of rational transition weights on tape -/
namespace IntervalSums.Machine
open Dot
open Enumerate (Input)

theorem width_prod (l : List Rat) :
    width l.prod ≤ (table ratField l).length + 1 := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.prod_cons,table_cons,Frame.length_encode]
    have := encoded_lower a
    have := width_mul a l.prod
    omega

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {l : ι → List Rat}

theorem PT.prodRat (h : PT R x (fun i => table ratField (l i))) :
    PT R x (fun i => ratField (l i).prod) := by
  let s := fun i k => ratField ((l i).take k).prod
  have init : PT R x (fun i => s i 0) := by
    simpa only [s,List.take_zero,List.prod_nil] using PT.const h.input (ratField 1)
  have hc := h.output.pull (fun j : StepIndex l => j.1)
  have ha : Short (fun j : StepIndex l => R j.1) (fun j => s j.1 j.2.val) := by
    refine (((hc.inc 1).scale 4).inc 3).mono (fun j => ?_)
    have hw := width_prod ((l j.1).take j.2.val)
    have hl := table_take ratField (l j.1) j.2.val
    unfold s
    exact Nat.le_trans (encoded_upper _) (by dsimp only; omega)
  have hb : Short (fun j : StepIndex l => R j.1) (fun j => ratField (record l j)) := by
    refine hc.mono (fun j => ?_)
    have hl := table_drop ratField (l j.1) j.2.val
    rw [List.drop_eq_getElem_cons j.2.isLt,table_cons,Frame.length_encode] at hl
    dsimp only [record]
    omega
  have z := PT.id (hb.pair ha)
  have r := z.right.mulRat z.left
  have hs := h.fold s init (r.eq (fun j => by
    simp only [s,List.take_succ_eq_append_getElem j.2.isLt,List.prod_append,
      List.prod_singleton,record]))
  exact hs.eq (fun i => by simp only [s,List.take_length])


variable {A : ι → Type} {v : (i : ι) → List (A i)} {enc : (i : ι) → A i → Tape}

theorem PT.prodMapRat (h : PT R x (fun i => table (enc i) (v i)))
    (f : (i : ι) → A i → Rat)
    (body : PT (fun j : StepIndex v => R j.1)
      (fun j => Frame.encode (enc j.1 (record v j)) (x j.1))
      (fun j => ratField (f j.1 (record v j)))) :
    PT R x (fun i => ratField ((v i).map (f i)).prod) := by
  apply PT.prodRat
  apply (h.tabulate (fun i a => ratField (f i a)) body).eq
  intro i
  rw [table,table,List.map_map]
  rfl

theorem PT.prodInput {Z : ι → Type} [∀ i, Fintype (Z i)] {en : (i : ι) → Z i → Tape}
    (l : (i : ι) → Input (Z i)) (h : PT R x (fun i => table (en i) (l i).data))
    (f : (i : ι) → Z i → ℚ)
    (body : PT (fun j : StepIndex (fun i => (l i).data) => R j.1)
      (fun j => Frame.encode (en j.1 (record (fun i => (l i).data) j)) (x j.1))
      (fun j => ratField (f j.1 (record (fun i => (l i).data) j)))) :
    PT R x (fun i => ratField (∏ z, f i z)) := by
  classical
  apply (h.prodMapRat f body).eq
  intro i
  have he : (l i).data.toFinset = Finset.univ := by ext z; simp [(l i).complete]
  rw [← List.prod_toFinset _ (l i).nodup,he]

end IntervalSums.Machine
