/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathOptimal
public import IntervalSums.MachineDivApply

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Unpacking a path on tape

A quotient and remainder step exposes the first edge index and the
code of the remaining suffix. All indices are written in forward order,
including leading and trailing zeros. No random access to a bit of the
path code is used.
-/
namespace IntervalSums.Machine.Path.Digits
open SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

def divide : Prog := ⟨_,DivisionApply.machine,.header true⟩
def skipField : Prog := ⟨_,Fields.fields Fields.skip,.header false⟩

theorem skip_run (a : Nat) (xs ys : Tape) :
    Runs skipField (size a+2) (cons a xs) ys xs ys :=
  ⟨_,Nat.le_refl _,Fields.Phase.done,Fields.skip_field a xs ys⟩

theorem div_run (z b i : Nat) (xs ys : Tape) (hi : i < b) :
    Runs divide (DivisionApply.time (size (z*b+i)+size b))
      (cons (z*b+i) (cons b xs)) ys xs (cons z (cons i ys)) := by
  obtain ⟨k,hk,h⟩ := DivisionApply.run (z*b+i) b xs ys
  have he : (z*b+i)/b = z := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hi,Nat.zero_add]
  have hr : (z*b+i)%b = i := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  rw [he,hr,List.append_assoc,List.append_assoc] at h
  rw [List.length_append] at hk
  exact ⟨k,(by omega : k ≤ 2*k).trans hk,DivisionApply.State.done,h⟩

def takeDigit := rev push ⋄ swap ⋄ divide ⋄ rev swap ⋄ rev push ⋄ rev push

def digitTime (s : Nat) := DivisionApply.time (2*s) + 18*s + 19

theorem size_mono {a b : Nat} (h : a ≤ b) : size a ≤ size b := by
  rw [size,size,length_field,length_field]
  have := Dot.digits_mono h
  omega

theorem small_tail {z b i s : Nat} (h : size (z*b+i) ≤ s) (hi : i < b) : size z ≤ s :=
  (size_mono ((Nat.le_mul_of_pos_right _ (show b > 0 by omega)).trans
    (Nat.le_add_right _ _))).trans h

theorem take_run {s : Nat} (z b i : Nat) (xs ys : Tape) (hi : i < b)
    (hz : size (z*b+i) ≤ s) (hb : size b ≤ s) :
    Runs takeDigit (digitTime s) (cons (z*b+i) xs) (cons b ys)
      (cons z (cons i xs)) ys := by
  have h := (move b ys (cons (z*b+i) xs)).rev.seq (SumProgram.flip b (z*b+i) xs ys)
  have he := (h.seq (div_run z b i xs ys hi)).seq (SumProgram.flip z i ys xs).rev
  apply ((he.seq (move i _ _).rev).seq (move z _ _).rev).mono
  have := DivisionApply.time_mono (show size (z*b+i)+size b ≤ 2*s by omega)
  have := small_tail hz hi
  have := (size_mono hi.le).trans hb
  unfold digitTime
  omega

def commands (b : Nat) : Nat → Tape
  | 0 => [false]
  | n+1 => true :: cons b (commands b n)

theorem length_commands (b n : Nat) : (commands b n).length = n*(size b+1)+1 := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih =>
    rw [commands,List.length_cons,cons,List.length_append,ih,Nat.succ_mul]
    unfold size
    omega

variable {G : Type} [DecidableEq G] (o : Enumerate.Input G) {n s : Nat}

def indices (p : Fin n → G) := List.ofFn fun j => o.data.idxOf (p j)

theorem follows (p : Fin n → G) (xs : Tape)
    (hp : size (DP.pack o n p) ≤ s) (hb : size (o.data.length+1) ≤ s) :
    Runs (More.program (rev takeDigit)) (n*(digitTime s+2)+1)
      (commands (o.data.length+1) n) (cons (DP.pack o n p) xs)
      [] (cons 0 (((indices o p).reverse.flatMap field) ++ xs)) := by
  induction n generalizing xs with
  | zero =>
    rw [Nat.zero_mul,indices,List.ofFn_zero,DP.pack]
    exact More.stop _ _ _
  | succ n ih =>
    let z := DP.pack o n (fun j => p j.succ)
    let i := o.data.idxOf (p 0)
    have hi : i < o.data.length+1 := Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr (o.complete _))
    rw [DP.pack] at hp ⊢
    have hu := take_run z _ i xs (commands (o.data.length+1) n) hi hp hb
    have hv := ih (fun j => p j.succ) (cons i xs) (small_tail hp hi)
    rw [commands,indices,List.ofFn_succ,List.reverse_cons,List.flatMap_append,List.append_assoc,
      List.flatMap_singleton,Nat.succ_mul n]
    exact (More.cons (rev takeDigit) hu.rev hv).mono (by omega)

def reorder := Batch.Loop.program push

theorem reorder_run (is : List Nat) (h : ∀ i ∈ is, size i ≤ s) (ys : Tape) :
    Runs reorder (is.length*(2*s+4)) (is.flatMap field) ys [] (is.reverse.flatMap field ++ ys) := by
  induction is generalizing ys with
  | nil => exact ⟨0,Nat.zero_le _,none,rfl,rfl⟩
  | cons i is ih =>
    have hp : 0 < (cons i (is.flatMap field)).length := by simp [cons]
    obtain ⟨k,hk,hu⟩ := Batch.Loop.invoke push hp (move i (is.flatMap field) ys)
    obtain ⟨j,hj,q,hg,hs⟩ := ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)) (cons i ys)
    have := h i List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul is.length,List.reverse_cons,List.flatMap_append,
      List.append_assoc,List.flatMap_singleton,List.flatMap_cons]
    exact ⟨_,by omega,q,(Batch.Loop.machine push).run_append hu hg,hs⟩

def extract := rev (More.program (rev takeDigit)) ⋄ skipField ⋄ reorder
def extractTime (s n : Nat) := n*(digitTime s+2)+8+n*(2*s+4)

theorem extract_run (p : Fin n → G)
    (hp : size (DP.pack o n p) ≤ s) (hb : size (o.data.length+1) ≤ s) :
    Runs extract (extractTime s n)
      (field (DP.pack o n p)) (commands (o.data.length+1) n) [] ((indices o p).flatMap field) := by
  have hu := (follows o p [] hp hb).rev
  unfold cons at hu
  rw [List.append_nil,List.append_nil] at hu
  have hr := reorder_run (s := s) (indices o p).reverse (by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hi)
    exact (size_mono (Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr (o.complete _))).le).trans hb) []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,indices,List.length_ofFn] at hr
  exact (hu.seq (skip_run 0 _ _)).seq hr

end IntervalSums.Machine.Path.Digits
