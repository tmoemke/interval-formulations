/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCode
public import IntervalSums.MachineSumProgram
public import IntervalSums.MachineFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating all candidate words on four tapes

From a single unary depth, descend the complete binary tree. The first
stack holds the remaining depth. The second holds the current path with
the most recent choice on top. Descend first on a one, so prepending
each new word to the output puts the words in lexicographic order.
Copying a path at a leaf temporarily uses the third stack. Each bit is
preceded by a one and a zero terminates each word, including the empty
word. No control state depends on the depth or the number of words.
-/
namespace IntervalSums.Machine.Words
open Fields Multitape SumProgram CutCode

inductive State where
  | down | write | mark | restore | up | next | clean | done
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [down,write,mark,restore,up,next,clean,done]
  complete s := by cases s <;> decide
  instruction q h :=
    match q with
    | .down =>
      match h.src with
      | some true => some (.down, ⟨.pop,.push true,.stay,.stay⟩)
      | _ => some (.write, ⟨.stay,.stay,.stay,.push false⟩)
    | .write =>
      match h.width with
      | some b => some (.mark, ⟨.stay,.pop,.push b,.push b⟩)
      | none => some (.restore, ⟨.stay,.stay,.stay,.stay⟩)
    | .mark => some (.write, ⟨.stay,.stay,.stay,.push true⟩)
    | .restore =>
      match h.buf with
      | some b => some (.restore, ⟨.stay,.push b,.pop,.stay⟩)
      | none => some (.up, ⟨.stay,.stay,.stay,.stay⟩)
    | .up =>
      match h.width with
      | some true => some (.next, ⟨.stay,.pop,.stay,.stay⟩)
      | some false => some (.up, ⟨.push true,.pop,.stay,.stay⟩)
      | none => some (.clean, ⟨.stay,.stay,.stay,.stay⟩)
    | .next => some (.down, ⟨.stay,.push false,.stay,.stay⟩)
    | .clean => h.src.map fun b => (if b then .clean else .done, ⟨.pop,.stay,.stay,.stay⟩)
    | .done => none

def program : Prog := ⟨State, machine, down⟩

def output (n : Nat) := (bitStrings n).foldr Frame.encode []

def stream (n : Nat) (path y : Tape) :=
  ((bitStrings n).map fun x => path.reverse ++ x).foldr Frame.encode y

theorem stream_succ (n : Nat) (path y : Tape) :
    stream (n+1) path y = stream n (false :: path) (stream n (true :: path) y) := by
  simp only [stream, bitStrings, List.map_append, List.foldr_append, List.map_map,
    Function.comp_def, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem tail_append (w x y : Tape) : Frame.encode w (x ++ y) = Frame.encode w x ++ y := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [Frame.encode, ih, List.cons_append]

theorem stream_nil (n : Nat) (y : Tape) : stream n [] y = output n ++ y := by
  simp only [stream, output, List.reverse_nil, List.nil_append, List.map_id_fun', id_eq]
  induction bitStrings n with
  | nil => rfl
  | cons w ws ih => rw [List.foldr_cons, List.foldr_cons, ih, tail_append]

theorem write_run (x path buf w y : Tape) :
    machine.run (2*path.length+1) (write,⟨x,path,buf,Frame.encode w y⟩) =
      some (restore,⟨x,[],path.reverse ++ buf,Frame.encode (path.reverse ++ w) y⟩) := by
  induction path generalizing buf w with
  | nil => rfl
  | cons b path ih =>
    rw [List.reverse_cons, List.append_assoc, List.append_assoc, List.singleton_append,
      List.singleton_append, List.length_cons, Nat.mul_succ]
    exact ih (b :: buf) (b :: w)

theorem restore_run (x path buf y : Tape) :
    machine.run (buf.length+1) (restore,⟨x,path,buf,y⟩) =
      some (up,⟨x,buf.reverse ++ path,[],y⟩) := by
  induction buf generalizing path with
  | nil => rfl
  | cons b buf ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: path)

theorem leaf (x path y : Tape) :
    machine.run (3*path.length+3) (down,⟨false :: x,path,[],y⟩) =
      some (up,⟨false :: x,path,[],Frame.encode path.reverse y⟩) := by
  have hw := write_run (false :: x) path [] [] y
  rw [List.append_nil] at hw
  have hr := restore_run (false :: x) [] path.reverse (Frame.encode path.reverse y)
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hr
  rw [show 3*path.length+3 = (2*path.length+1+(path.length+1))+1 by omega]
  have h := machine.run_append hw hr
  exact h

def work : Nat → Nat → Nat
  | 0, d => 3*d+3
  | n+1, d => work n (d+1) + 2 + work n (d+1) + 2

theorem work_eq (n d : Nat) : work n d + 4 = 2^n * (3*(d+n)+7) := by
  induction n generalizing d with
  | zero => simp [work, Nat.add_assoc]
  | succ n ih =>
    rw [work, Nat.pow_succ, Nat.mul_right_comm, show d+(n+1)=d+1+n by omega,
      ← ih]
    omega

theorem unary_succ (n : Nat) : unary (n+1) = true :: unary n := by
  simp [unary, List.replicate_succ]

/-- At each return, the remaining depth is restored. The top choice
determines whether to visit the second child or to return to the parent. -/
theorem descend (n : Nat) (path x y : Tape) :
    machine.run (work n path.length) (down,⟨unary n ++ x,path,[],y⟩) =
      some (up,⟨unary n ++ x,path,[],stream n path y⟩) := by
  induction n generalizing path y with
  | zero =>
    simp only [stream, bitStrings, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, List.append_nil]
    exact leaf x path y
  | succ n ih =>
    let z := stream n (true :: path) y
    have r := ih (true :: path) y
    have b : machine.run 2 (up,⟨unary n ++ x,true :: path,[],z⟩) =
        some (down,⟨unary n ++ x,false :: path,[],z⟩) := rfl
    have l := ih (false :: path) z
    have a : ∀ t, machine.run 1 (up,⟨unary n ++ x,false :: path,[],t⟩) =
        some (up,⟨true :: (unary n ++ x),path,[],t⟩) := fun _ => rfl
    rw [work, stream_succ, unary_succ, List.cons_append]
    have h := machine.run_append (machine.run_append (machine.run_append r b) l) (a _)
    exact h

theorem clean_run (n : Nat) (x y : Tape) :
    machine.run (n+1) (State.clean,streams (unary n ++ x) y) = some (done,streams x y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unary_succ, List.cons_append]; exact ih

def stackTime (n : Nat) := work n 0 + 1 + (n+1)

theorem stackTime_eq (n : Nat) : stackTime n + 2 = 2^n * (3*n+7) + n := by
  have hw := work_eq n 0
  rw [Nat.zero_add] at hw
  unfold stackTime
  omega

theorem halts (n : Nat) (x y : Tape) :
    machine.Halts (stackTime n) (down,streams (unary n ++ x) y)
      (done,streams x (output n ++ y)) := by
  have d := descend n [] x y
  rw [stream_nil] at d
  have c : ∀ t, machine.run 1 (up,streams (unary n ++ x) t) =
      some (State.clean,streams (unary n ++ x) t) := fun _ => rfl
  exact ⟨machine.run_append (machine.run_append d (c _)) (clean_run n x _), rfl⟩

/-- This can be used as a subroutine even with data on both streams. -/
theorem run (n : Nat) (x y : Tape) :
    Runs program (stackTime n) (unary n ++ x) y x (output n ++ y) :=
  ⟨_, Nat.le_refl _, done, halts n x y⟩

def tm := compile machine
def time (n : Nat) := 2 * (2^n * (3*n+7) + n - 2)

theorem tapes (n : Nat) :
    tm.Halts (time n) (setup (down,streams (unary n) []))
      (setup (done,streams [] (output n))) ∧
    ∀ k ≤ time n, ∀ z, tm.run k (setup (down,streams (unary n) [])) = some z →
      space z.2 ≤ n + 5 + 4*k := by
  constructor
  · have h := simulate machine (halts n [] [])
    rw [List.append_nil, List.append_nil] at h
    rw [time, ← stackTime_eq, Nat.add_sub_cancel]
    exact h
  · intro k _ z hz
    have h := tm.run_space hz
    simp only [setup, streams, space, layout, span_strip, length_unary, List.length_nil] at h
    unfold space
    omega


theorem word_length {w : Tape} {n : Nat} (h : w ∈ bitStrings n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [bitStrings] at h; rw [h]; rfl
  | succ n ih =>
    rw [bitStrings, List.mem_append] at h
    rcases h with h | h <;> obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h <;>
      rw [List.length_cons, ih hx]

theorem length_output (n : Nat) : (output n).length = 2^n * (2*n+1) := by
  rw [← length_bitStrings]
  have h : ∀ l : List Tape, (∀ w ∈ l, w.length = n) →
      (l.foldr Frame.encode []).length = l.length * (2*n+1) := by
    intro l
    induction l with
    | nil => intro; simp
    | cons w l ih =>
      intro hw
      rw [List.foldr_cons, Frame.length_encode, hw w List.mem_cons_self,
        ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul l.length]
      omega
  exact h _ (fun _ hw => word_length hw)

/-- Specialization to the list used for the counter construction. -/
theorem candidate_words (k m h K : Nat) :
    let b := 2*K * rankBits k m h
    tm.Halts (time b) (setup (down,streams (unary b) []))
      (setup (done,streams [] ((bitStrings b).foldr Frame.encode []))) ∧
    ((bitStrings b).map fun x => (CutCode.unpack (widthOf k) (h+1) (2*K) x).1) =
      candidates k m h K :=
  ⟨(tapes _).1,rfl⟩

end IntervalSums.Machine.Words
