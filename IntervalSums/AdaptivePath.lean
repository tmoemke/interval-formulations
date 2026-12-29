/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptivePartsPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A single descending pass for a binary insertion
The prefix and suffix are already in their final form. The pending
subtree has at most one child which needs a change.
-/
namespace IntervalSums.Adaptive
open Machine
namespace Path

structure Cursor where
  C : ℕ
  z : ℕ
  h : ℕ
  k : ℕ
  J : Cell
  t : Tree
  pre : Tape
  post : Tape

namespace Cursor
def room (a : Cursor) := a.t.room a.C

def goL (a : Cursor) (d : Bool) : Cursor :=
  ⟨a.C,a.z,a.h-1,a.k-a.room,a.J.left,a.t.lower,
   a.pre ++ a.t.filled d a.room,a.t.upper.code ++ a.post⟩
def goR (a : Cursor) (d : Bool) : Cursor :=
  ⟨a.C,a.z,a.h-1,a.k-a.room,a.J.right,a.t.upper,
   a.pre ++ a.t.filled d a.room ++ a.t.lower.code,a.post⟩

def step (a : Cursor) (d : Bool) : Cursor :=
  if a.h = 0 then a else if a.k ≤ a.room then a
  else if a.z ≤ a.J.mid then a.goL d else a.goR d

def goal (a : Cursor) (d : Bool) : Tape :=
  a.pre ++ (Tree.push a.C d a.z a.h a.t a.J a.k).code ++ a.post

def finish (a : Cursor) (d : Bool) : Tape :=
  a.pre ++ a.t.filled d a.k ++
    (if a.h = 0 then Tree.nil.code ++ Tree.nil.code
     else a.t.lower.code ++ a.t.upper.code) ++ a.post

theorem preserves (a : Cursor) (d : Bool) : (a.step d).goal d = a.goal d := by
  unfold step
  split
  · rfl
  next h =>
    split
    · rfl
    next k =>
      obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero h
      split <;> rename_i z <;>
        simp [goal,goL,goR,e,Tree.push,room,Tree.grow_code,z,
          show ¬a.k ≤ a.t.room a.C from k]

def run (a : Cursor) (d : Bool) : ℕ → Cursor
  | 0 => a
  | m+1 => (run a d m).step d

theorem advances (a : Cursor) (d : Bool) (m : ℕ) :
    (a.run d m).h ≤ a.h - m ∨ (a.run d m).k ≤ (a.run d m).room := by
  induction m with
  | zero => exact Or.inl le_rfl
  | succ m ih =>
    rw [run,step]
    split_ifs <;> (try simp only [goL,goR]) <;> omega

theorem final (a : Cursor) (d : Bool) : (a.run d a.h).finish d = a.goal d := by
  have invariant (m : ℕ) : (a.run d m).goal d = a.goal d := by
    induction m with
    | zero => rfl
    | succ m ih => rw [run,preserves,ih]
  rw [← invariant a.h]
  have h := a.advances d a.h
  generalize a.run d a.h = b at *
  cases e : b.h with
  | zero => simp [goal,finish,e,Tree.push,Tree.grow_code]
  | succ n =>
    have u : b.k ≤ b.t.room b.C := by change b.k ≤ b.room; omega
    simp [goal,finish,e,Tree.push,u,Tree.grow_code]

def code (a : Cursor) :=
  field a.C ++ (field a.z ++ (field a.h ++ (field a.k ++
    Frame.encode a.J.code (Frame.encode a.t.code (Frame.encode a.pre a.post)))))

def size (a : Cursor) :=
  (field a.C).length + (field a.z).length + (field a.h).length + (field a.k).length +
  2*a.J.size + 2*(a.t.code.length + a.pre.length + a.post.length) + 3

theorem cost (a : Cursor) : a.code.length ≤ a.size := by
  have := a.J.size_code
  simp only [size,code,List.length_append,Frame.length_encode]; omega

theorem dig_add (p k : ℕ) : digits (p+k) ≤ digits p + digits k + 1 := by
  apply digits_le (Nat.succ_pos _)
  rw [pow_succ]
  have : p < 2^(digits p+digits k) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (digits p) _))
  have : k < 2^(digits p+digits k) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (digits k) _))
  omega

theorem local_size (t : Tree) (d : Bool) (k : ℕ) :
    (t.filled d k).length + t.lower.code.length + t.upper.code.length ≤
      t.code.length + 8*digits k + 20 := by
  have b := dig_add (t.atRoot true) k
  have c := dig_add (t.atRoot false) k
  cases t <;> cases d <;>
    simp [Tree.filled,Tree.headCode,Tree.lower,Tree.upper,Tree.atRoot,Frame.length_encode,show digits 0 = 1 from rfl] at * <;>
    omega

theorem step_bound (a : Cursor) (d : Bool) :
    (a.step d).k ≤ a.k ∧ (a.step d).size ≤ a.size + 16*digits a.C + 40 ∧
    (a.step d).C = a.C := by
  have h : digits a.room ≤ digits a.C := Dot.digits_mono (Nat.sub_le ..)
  have := local_size a.t d a.room
  have := a.J.smaller
  have := Dot.digits_mono (Nat.sub_le a.k a.room)
  have := Dot.digits_mono (Nat.sub_le a.h 1)
  unfold step
  split_ifs <;> simp only [goL,goR,size,List.length_append,length_field] <;> exact ⟨by omega,by omega,True.intro⟩

theorem run_bound (a : Cursor) (d : Bool) (m : ℕ) :
    (a.run d m).size ≤ a.size + m*(16*digits a.C + 40) ∧ (a.run d m).C = a.C := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    rw [run,Nat.succ_mul]
    have h := ((a.run d m).step_bound d).2
    rw [ih.2] at h; omega

end Cursor
end Path
end IntervalSums.Adaptive
