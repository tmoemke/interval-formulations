/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAllGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the expanded tensor instructions

The input lists a literal bit or a unary table position. Each position
costs at most the length of the common table in fields plus one.
Bounding script lengths by their expansions at depth zero avoids any
assumption about the values at later depths.
-/
namespace IntervalSums.Machine

theorem Script.bits_le {α : Type} [DecidableEq α] (o : Enumerate.Input α)
    (s : Script.Code α) (f : α → Rat) :
    (bits o s).length ≤ (render f s).length * (o.data.length+2) := by
  induction s with
  | nil => simp [bits, render]
  | cons a s ih =>
    have h : (Gather.code (command o a)).length ≤ (read f a).length * (o.data.length+2) := by
      have h₁ : 1 ≤ (read f a).length := by
        cases a <;> simp [read]
      have h₂ : (Gather.code (command o a)).length ≤ o.data.length+2 := by
        cases a with
        | inl => simp [command, Gather.code]
        | inr i =>
          have hi := List.idxOf_lt_length_iff.mpr (o.complete i)
          simp only [command, Gather.code, List.length_cons, length_unary]
          omega
      exact h₂.trans (Nat.le_mul_of_pos_left _ h₁)
    rw [bits, List.map_cons, List.flatMap_cons, List.length_append, render,
      List.flatMap_cons, List.length_append, Nat.add_mul]
    exact Nat.add_le_add h ih

namespace AllGram
open Signed Signed.Gram Flow Flow.TreeGram
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

variable {S T C D : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i j, Input (Q i × Q j)) (keys : List (Signed.Fields C D))
    (o : Input (Index S Q)) [DecidableEq C] [DecidableEq D]
    {d b N r k : ℕ} (h : ∀ i, Data G (A i) d b) (c : Capacity G N)
    (hr : b ≤ 2^r) (hq : ∀ i, Fintype.card (Q i) ≤ k)

def updateSize (a t k w : ℕ) :=
  a * GramDot.tripleBound w (t * GramDot.pairBound (k^2)) * (a+2)

def finalSize (m a s k w : ℕ) :=
  (m+1 + m^2 * GramDot.bound w (s*k^2)) * (a+2)

include h c hr hq

theorem update_length :
    (Script.bits o (Schedule.step o (jobs G A ts qs))).length ≤
      updateSize o.data.length (Fintype.card T) k (8*r*(N+1)) := by
  let v := value G A 0
  refine (Script.bits_le _ _ v).trans (Nat.mul_le_mul_right _ ?_)
  rw [Schedule.step, Script.render_flatMap]
  generalize o.data = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm
      (xs.length * _)]
    apply Nat.add_le_add _ ih
    obtain ⟨i,j,s,q⟩ := x
    rw [Tensor.render_sum, jobs, Tensor.jobs_eq G ((A i).tensor (A j)) (place i j) ts (qs i j) s q 0 v (fun _ => rfl)]
    have he := GramDot.triples_length G (A i) (A j) (h i) (h j) c hr ts (qs i j) 0 s q
    rw [GramDot.length_order, GramDot.length_order, Fintype.card_prod] at he
    have hu : Fintype.card (Q i) * Fintype.card (Q j) ≤ k^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hq i) (hq j)
    have hp := Nat.add_le_add (Nat.add_le_add_left hu 1) (Nat.mul_le_mul hu hu)
    exact he.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)) _)

theorem final_length :
    (Script.bits o (finish G A ss qs keys)).length ≤
      finalSize keys.length o.data.length (Fintype.card S) k (8*r*(N+1)) := by
  have he := Script.bits_le o (finish G A ss qs keys) (value G A (Fintype.card S))
  rw [finish_eq] at he
  exact he.trans (Nat.mul_le_mul_right _ (GramDot.source_length G A ss qs keys h c hr hq))

end AllGram
end IntervalSums.Machine

namespace IntervalSums.Machine

theorem Schedule.monotone {n m k l m' k' : Nat} (hm : m ≤ m') (hk : k ≤ k') :
    cost n m k l ≤ cost n m' k' l := by
  have ha : Script.allowance m l ≤ Script.allowance m' l := by
    have := Nat.mul_le_mul_right (3*l+3) hm
    have := Round.stackTime_mono this
    unfold Script.allowance Gather.cost
    omega
  have hb : bodySize n m l ≤ bodySize n m' l := by
    unfold bodySize
    exact Nat.add_le_add_left (Nat.mul_le_mul_left n (by omega)) _
  have hi := Iterate.cost_mono (Nat.le_refl n) ha (Nat.le_refl l)
    (show 2*m+1 ≤ 2*m'+1 by omega)
  have hc := Keep.cost_mono hi hb (Nat.le_refl l)
  have hd := Nat.mul_le_mul_right (3*l+3) hk
  have he := Batch.stackTime_mono hd
  simp only [cost, size, Gather.cost]
  omega

theorem Assemble.Computes.mono {p : SumProgram.Prog} {t v : Nat} {x y : Tape}
    (h : Computes p t x y) (ht : t ≤ v) : Computes p v x y := by
  obtain ⟨k,hk,q,hq,hw⟩ := h
  refine ⟨k,hk.trans ht,q,hq,?_⟩
  intro i hi z he
  exact (hw i hi z he).trans (by omega)

end IntervalSums.Machine
