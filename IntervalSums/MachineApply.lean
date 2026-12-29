/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineFrame
public import IntervalSums.MachineArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arithmetic inside a stream of fields

The two operands occur at the front of an arbitrary input stream. Only these
two fields are framed. The framed subroutine evaluates them above the rest
of the stream. Finally remove the frame and prepend the canonical result
to an arbitrary output stream. The time bound includes these conversions.
-/
namespace IntervalSums.Machine.Apply
open Fields Multitape

inductive State where
  | header (more : Bool)
  | body (more : Bool)
  | init
  | pack
  | mark
  | call (q : Frame.State Arithmetic.State)
  | unpack
  | get
  | restore
  | done
  deriving DecidableEq, Repr

open State
variable (op : Arithmetic.Kind)

def sub := Frame.machine (Arithmetic.machine op)

def machine : Control State where
  enumerate _ := [header true, header false, body true, body false, init, pack, mark,
    unpack, get, restore, done] ++ (sub op).states.map call
  complete q := by
    cases q with
    | call v => exact List.mem_append_right _ (List.mem_map_of_mem ((sub op).complete v))
    | header b | body b => apply List.mem_append_left; cases b <;> decide
    | _ => apply List.mem_append_left; decide
  instruction q h :=
    match q with
    | .header more => h.src.map fun b => (if b then header more else body more,
        ⟨.pop, save b true, .push b, .stay⟩)
    | .body more =>
      match h.width with
      | some _ => h.src.map fun b => (body more, ⟨.pop,.pop,.push b,.stay⟩)
      | none => some (if more then header false else init, Arithmetic.idle)
    | .init => some (pack, ⟨.push false,.push false,.stay,.push false⟩)
    | .pack =>
      match h.buf with
      | some b => some (mark, ⟨.push b,.stay,.pop,.stay⟩)
      | none => some (call (.start (.header true)), ⟨.stay,.stay,.push false,.stay⟩)
    | .mark => some (pack, ⟨.push true,.stay,.stay,.stay⟩)
    | .call v =>
      match (sub op).instruction v h with
      | some (v',a) => some (call v', a)
      | none => some (unpack, ⟨.pop,.pop,.pop,.stay⟩)
    | .unpack => h.dst.map fun b => (if b then get else restore, ⟨.stay,.stay,.stay,.pop⟩)
    | .get => h.dst.map fun b => (unpack, ⟨.stay,.stay,.push b,.pop⟩)
    | .restore =>
      match h.buf with
      | some b => some (restore, ⟨.stay,.stay,.pop,.push b⟩)
      | none => some (done, Arithmetic.idle)
    | .done => none

def clean (q : State) (xs ys : Tape) : Config State := (q, ⟨xs,[],[],ys⟩)

theorem parse_header (m : Bool) (k : Nat) (xs w acc ys : Tape) :
    (machine op).run (k+1) (header m, ⟨unary k ++ xs, w, acc, ys⟩) =
      some (body m, ⟨xs, List.replicate k true ++ w, (unary k).reverse ++ acc, ys⟩) := by
  induction k generalizing w acc with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary,List.replicate_succ],
      List.reverse_cons, List.append_assoc, List.singleton_append, List.replicate_succ',
      List.append_assoc, List.singleton_append]
    exact ih (true :: w) (true :: acc)

theorem parse_body (m : Bool) (bits xs acc ys : Tape) :
    (machine op).run (bits.length+1)
      (body m, ⟨bits ++ xs, List.replicate bits.length true, acc, ys⟩) =
      some (if m then header false else init, ⟨xs, [], bits.reverse ++ acc, ys⟩) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, List.replicate_succ]
    exact ih (b :: acc)

theorem parse_field (m : Bool) (v : Nat) (xs acc ys : Tape) :
    (machine op).run ((field v).length+1) (header m, ⟨field v ++ xs,[],acc,ys⟩) =
      some (if m then header false else init, ⟨xs,[],(field v).reverse ++ acc,ys⟩) := by
  have ha := parse_header op m (digits v) (word (digits v) v ++ xs) [] acc ys
  have hb := parse_body op m (word (digits v) v) xs ((unary (digits v)).reverse ++ acc) ys
  rw [List.append_nil] at ha
  rw [length_word] at hb
  rw [show (field v).length + 1 = digits v + 1 + (digits v + 1) by
        rw [length_field]; omega,
      field, List.append_assoc, List.reverse_append, List.append_assoc]
  exact (machine op).run_append ha hb

theorem parse (a b : Nat) (xs ys : Tape) :
    (machine op).run ((field a ++ field b).length + 2)
      (clean (header true) (field a ++ field b ++ xs) ys) =
      some (init, ⟨xs,[],(field a ++ field b).reverse,ys⟩) := by
  have ha := parse_field op true a (field b ++ xs) [] ys
  rw [List.append_nil] at ha
  rw [List.append_assoc, List.reverse_append, List.length_append,
    show (field a).length + (field b).length + 2 =
      (field a).length + 1 + ((field b).length + 1) by omega]
  exact (machine op).run_append ha (parse_field op false b xs _ ys)

theorem pack_run (bits acc xs ys : Tape) :
    (machine op).run (2 * bits.length + 1)
      (pack, ⟨Frame.encode acc xs,[false],bits,false::ys⟩) =
      some (call (.start (.header true)),
        ⟨Frame.encode (bits.reverse ++ acc) xs,[false],[false],false::ys⟩) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(bits.length+1)+1 = 2*bits.length+1+1+1 by omega]
    exact ih (b :: acc)

def suffixes (xs ys : Tape) : Four Tape := ⟨xs, [], [], ys⟩
def lift (x : Config (Frame.State Arithmetic.State)) : Config State := (call x.1,x.2)

theorem prepare (a b : Nat) (xs ys : Tape) :
    (machine op).run (3 * (field a ++ field b).length + 4)
      (clean (header true) (field a ++ field b ++ xs) ys) =
      some (lift (Frame.initial (Arithmetic.input a b) (suffixes xs ys))) := by
  have hp := pack_run op (field a ++ field b).reverse [] xs ys
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp
  have h : (machine op).run (2 * (field a ++ field b).length + 1 + 1)
      (init, ⟨xs,[],(field a ++ field b).reverse,ys⟩) =
      some (lift (Frame.initial (Arithmetic.input a b) (suffixes xs ys))) := hp
  rw [show 3 * (field a ++ field b).length + 4 = (field a ++ field b).length + 2 +
      (2 * (field a ++ field b).length + 1 + 1) by omega]
  exact (machine op).run_append (parse op a b xs ys) h

theorem unpack_run (bits acc xs ys : Tape) :
    (machine op).run (2 * bits.length + 1)
      (unpack, ⟨xs,[],acc,Frame.encode bits ys⟩) =
      some (restore, ⟨xs,[],bits.reverse ++ acc,ys⟩) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(bits.length+1)+1 = 2*bits.length+1+1+1 by omega]
    exact ih (b :: acc)

theorem restore_run (buf xs ys : Tape) :
    (machine op).run (buf.length+1) (restore, ⟨xs,[],buf,ys⟩) =
      some (clean done xs (buf.reverse ++ ys)) := by
  induction buf generalizing ys with
  | nil => rfl
  | cons b buf ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: ys)

theorem finish (c : Nat) (xs ys : Tape) :
    (machine op).run (3 * (field c).length + 3)
      (lift (Frame.final (Arithmetic.output c) (suffixes xs ys))) =
      some (clean done xs (field c ++ ys)) := by
  have h := unpack_run op (field c) [] xs ys
  rw [List.append_nil] at h
  have he := (machine op).run_append h (restore_run op _ xs ys)
  rw [List.reverse_reverse, List.length_reverse] at he
  rw [show 3 * (field c).length + 3 =
    2 * (field c).length + 1 + ((field c).length + 1) + 1 by omega]
  exact he

theorem call_run {t : Nat} {x y : Config (Frame.State Arithmetic.State)}
    (h : (sub op).run t x = some y) :
    (machine op).run t (lift x) = some (lift y) := by
  obtain ⟨v,a⟩ := x
  obtain ⟨w,b⟩ := y
  refine Control.lift_run (sub op) (machine op) call ?_ h
  intro s h s' ops e
  change (match (sub op).instruction s h with
    | some (s'',a) => some (call s'', a)
    | none => some (unpack, ⟨.pop,.pop,.pop,.stay⟩)) = _
  rw [e]

theorem dst_length {Q : Type} (p : Control Q) {t : Nat} {x y : Config Q}
    (h : p.run t x = some y) : y.2.dst.length ≤ x.2.dst.length + t := by
  induction t generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    simp [e]
  | succ t ih =>
    rw [Control.run] at h
    obtain ⟨x',e,hx⟩ := Option.bind_eq_some_iff.mp h
    have hs : x'.2.dst.length ≤ x.2.dst.length + 1 := by
      rw [Control.step] at e
      obtain ⟨a, _, he⟩ := Option.map_eq_some_iff.mp e
      rw [← he]
      change (a.2.dst.exec x.2.dst).length ≤ _
      cases a.2.dst <;> simp [Op.exec] <;> omega
    have := ih hx
    omega

/-- All four arithmetic operations can be used without clearing or
reencoding the unconsumed input or the previously emitted output. -/
theorem run (a b : Nat) (xs ys : Tape) :
    let s := (field a ++ field b).length
    ∃ n, 2*n ≤ 7 * Arithmetic.time op s + 6*s + 18 ∧ (machine op).Halts n
      (clean (header true) (field a ++ field b ++ xs) ys)
      (clean done xs (field (Arithmetic.eval op a b) ++ ys)) := by
  intro s
  obtain ⟨t, ht, h⟩ := Arithmetic.run_control op a b
  have hl := dst_length _ h.1
  change (field (Arithmetic.eval op a b)).length ≤ 0 + t at hl
  have hf := Frame.simulate _ h (suffixes xs ys)
  have hc := (machine op).run_append (prepare op a b xs ys) (call_run op hf.1)
  have he := (machine op).run_append hc (finish op _ xs ys)
  refine ⟨_, ?_, he, rfl⟩
  unfold s
  omega

theorem tapes (a b : Nat) (xs ys : Tape) :
    let s := (field a ++ field b).length
    ∃ n ≤ 7 * Arithmetic.time op s + 6*s + 18, (compile (machine op)).Halts n
      (setup (clean (header true) (field a ++ field b ++ xs) ys))
      (setup (clean done xs (field (Arithmetic.eval op a b) ++ ys))) := by
  obtain ⟨n,hn,h⟩ := run op a b xs ys
  exact ⟨_, hn, simulate _ h⟩

end IntervalSums.Machine.Apply
