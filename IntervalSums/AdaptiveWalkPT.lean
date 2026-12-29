/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveWalk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling a preorder traversal with a stack and output stream -/
namespace IntervalSums.Adaptive
open Machine

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

theorem entry_len {A : Type} {e : A → Tape} {v : A} {l : List A} (h : v ∈ l) :
    (e v).length ≤ (table e l).length := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  simp only [table_append,table_cons,List.length_append,Frame.length_encode]; omega

theorem row_pt {A : Type} {l : ι → List A} {e : A → Tape}
    (h : PT R x (fun i => table e (l i))) :
    Short (fun j : StepIndex l => R j.1) (fun j => e (record l j)) :=
  (h.output.pull (fun j : StepIndex l => j.1)).mono (fun j => entry_len (record_mem l j))

def Mark.present : Mark → Bool := Option.isSome

theorem present_pt {m : ι → Mark} (h : PT R x (fun i => raw (m i))) :
    PT R x (fun i => [(m i).present]) := by
  apply ((PT.const h.input (field 0)).ltNat h.bitLength.countNat).eq
  intro i; cases m i <;> simp [Mark.present,raw]

namespace Scan
variable {A : Type} {P : Scan A}

def Fast (Q : Scan A) : Prop :=
  ∀ {I : Type} {r : I → ℕ} {w : I → Tape} {b : I → A} {p q : I → ℕ},
  PT r w (fun i => Q.enc (b i)) → PT r w (fun i => field (p i)) →
  PT r w (fun i => field (q i)) →
  PT r w (fun i => table Q.enc (Q.kids (b i,some (p i,q i))))

theorem kids_pt (fast : P.Fast) {v : ι → A × Mark}
    (ha : PT R x (fun i => P.enc (v i).1)) (hm : PT R x (fun i => raw (v i).2)) :
    PT R x (fun i => table P.enc (P.kids (v i))) := by
  apply (present_pt hm).split
  · apply (PT.const (ha.input.pull Subtype.val) []).eq
    intro i
    have e : (v i.val).2 = none := by
      have := i.property; simpa [Mark.present] using this
    change [] = table P.enc (P.kids ((v i.val).1,(v i.val).2))
    rw [e]; rfl
  · let J := {i // (v i).2.present = true}
    let f := fun j : J => (v j.val).2.get j.property
    have he (j : J) : (v j.val).2 = some (f j) := (Option.some_get _).symm
    have h : PT (fun j : J => R j) (fun j => x j)
        (fun j => field (f j).1 ++ field (f j).2) := by
      apply (hm.pull Subtype.val).eq; intro j; rw [he]; rfl
    apply (fast (ha.pull Subtype.val) h.firstNat h.afterNat).eq
    intro j
    conv_rhs => change table P.enc (P.kids ((v j.val).1,(v j.val).2))
    rw [he]

variable {t : ι → Tree} {a : ι → A}

theorem run (fast : P.Fast) (ht : PT R x (fun i => (t i).code))
    (ha : PT R x (fun i => P.enc (a i))) (hb : Bound R (fun i => P.size (a i)))
    (f : ι → A × Mark → Tape)
    (body : let l := fun i => P.visit (t i) (a i)
            PT (fun j : StepIndex l => R j.1)
              (fun j => Frame.encode (P.label (record l j)) (x j.1))
              (fun j => f j.1 (record l j))) :
    PT R x (fun i => (P.visit (t i) (a i)).flatMap (f i)) := by
  let l := fun i => P.visit (t i) (a i)
  let e := fun v : A × Mark => raw v.2
  have h : PT R x (fun i => table e (l i)) := ht.eq fun i => (P.input _ _).symm
  let stk := fun i k => table P.enc (P.pending (l i) (a i) k)
  let out := fun i k => ((l i).take k).flatMap (f i)
  let state := fun i k => Frame.encode (x i) (Frame.encode (stk i k) (out i k))
  have init : PT R x (fun i => state i 0) :=
    (PT.id ht.input).pair ((ha.pair (PT.const ht.input [])).pair (PT.const ht.input []))
  let ix := fun j : StepIndex l => j.1
  have bn := h.size.count_bound
  have ss : Short (fun j : StepIndex l => R j.1) (fun j => stk j.1 j.2.val) := by
    apply ((((bn.scale 2).inc 1).mul ((hb.scale 2).inc 1)).pull ix).mono
    intro j
    apply (P.stack _ (a j.1) (fun v hv => P.bounded _ _ _ (List.take_subset _ _ hv))).trans
    apply Nat.mul_le_mul_right
    simp only [List.length_take,ix]; omega
  obtain ⟨d,hd⟩ := body.output
  have so : Short (fun j : StepIndex l => R j.1) (fun j => out j.1 j.2.val) := by
    apply ((bn.mul (((Bound.base R).inc 2).pow d)).pull ix).mono
    intro j
    apply (flat_bound ((l j.1).take j.2.val) (f j.1) ((R j.1+2)^d) ?_).trans
    · exact Nat.mul_le_mul_right _ (by rw [List.length_take]; exact Nat.min_le_right _ _)
    · intro v hv
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (List.take_subset _ _ hv)
      exact hd ⟨j.1,k,hk⟩
  let tail := fun j : StepIndex l => (P.pending (l j.1) (a j.1) j.2.val).tail
  have step : PT (fun j : StepIndex l => R j.1)
      (fun j => Frame.encode (e (record l j)) (state j.1 j.2.val))
      (fun j => state j.1 (j.2.val+1)) := by
    have z := PT.id ((row_pt h).pair (Short.pair (ht.input.pull ix) (ss.pair so)))
    have tst := z.right.right.left.eq (z := fun j =>
        Frame.encode (P.enc (record l j).1) (table P.enc (tail j))) (fun j => by
      obtain ⟨u,hu⟩ := P.top (t j.1) (a j.1) [] j.2.val j.2.isLt
      change P.pending (l j.1) (a j.1) j.2.val = (record l j).1 :: u at hu
      simp only [stk,tail,hu,table_cons,List.tail_cons])
    have new := (kids_pt (v := record l) fast tst.left z.left).append tst.right
    have val := ((tst.left.pair z.left).pair z.right.left).comp body
    apply (z.right.left.pair (new.pair (z.right.right.right.append val))).eq
    intro j
    simp only [state,stk,out,pending,List.take_succ_eq_append_getElem j.2.isLt,
      List.foldl_append,List.foldl_cons,List.foldl_nil,pop,table_append,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  exact (h.fold state init step).right.right.eq (fun i => by simp [out,l])

end Scan
end IntervalSums.Adaptive
