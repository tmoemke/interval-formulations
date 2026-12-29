/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDivCore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Division with canonical input and output

The first field is read high bit last. Its reversal provides the stream of
bits consumed by restoring division. We encode the remainder first to put
the quotient at the head of the result stream.
-/
namespace IntervalSums.Machine.Division
open Fields Binary Multitape State
open Arithmetic (raw length_raw value_raw)
theorem read_header (first : Bool) (n : Nat) (xs w dst : Tape) :
    machine.run (n+1) (header first, ⟨unary n ++ xs, w, [], dst⟩) =
      some (body first, ⟨xs, List.replicate n true ++ w, [], dst⟩) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by simp [unary, List.replicate_succ],
      show List.replicate (n+1) true ++ w = List.replicate n true ++ true :: w by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]]
    exact ih (true :: w)

theorem read_body (first : Bool) (bits xs buf dst : Tape) :
    machine.run (bits.length+1)
      (body first, ⟨bits ++ xs, List.replicate bits.length true, buf, dst⟩) =
      some (if first then header false else load,
        ⟨xs, [], kept (!first) bits.reverse ++ buf, kept first bits.reverse ++ dst⟩) := by
  induction bits generalizing buf dst with
  | nil => cases first <;> rfl
  | cons b bits ih =>
    rw [List.length_cons, List.replicate_succ, List.reverse_cons]
    cases first
    · specialize ih (b :: buf) dst
      simpa only [kept, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.singleton_append] using! ih
    · specialize ih buf (b :: dst)
      simpa only [kept, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.singleton_append] using! ih

theorem read_field (first : Bool) (n : Nat) (xs dst : Tape) :
    machine.run (2 * digits n + 2) (header first, ⟨field n ++ xs, [], [], dst⟩) =
      some (if first then header false else load,
        ⟨xs, [], kept (!first) (raw n).reverse, kept first (raw n).reverse ++ dst⟩) := by
  have a := read_header first (digits n) (raw n ++ xs) [] dst
  have b := read_body first (raw n) xs [] dst
  rw [List.append_nil] at a
  rw [length_raw, List.append_nil] at b
  rw [field, List.append_assoc, show 2 * digits n + 2 =
      digits n + 1 + (digits n + 1) by omega]
  exact machine.run_append a b

theorem load_run (buf y dst : Tape) :
    machine.run (buf.length+1) (load, ⟨[], y, buf, dst⟩) =
      some (readBit, ⟨[], buf.reverse ++ y, [], dst⟩) := by
  induction buf generalizing y with
  | nil => rfl
  | cons b buf ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: y)

def input (a b : Nat) : Config State := (header true, ⟨field a ++ field b, [], [], []⟩)
def output (q r : Nat) : Config State := (done, ⟨[], [], [], field q ++ field r⟩)

theorem prepare (a b : Nat) :
    machine.run (2 * digits a + 3 * digits b + 5) (input a b) =
      some (readBit, ⟨[], raw b, [], (raw a).reverse⟩) := by
  have x := read_field true a (field b) []
  have y := read_field false b [] (raw a).reverse
  have z := load_run (raw b).reverse [] (raw a).reverse
  simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, kept,
    List.append_nil, List.nil_append] at x y
  rw [List.length_reverse, length_raw, List.reverse_reverse, List.append_nil] at z
  rw [show 2 * digits a + 3 * digits b + 5 =
      (2 * digits a + 2 + (2 * digits b + 2)) + (digits b + 1) by omega]
  exact machine.run_append (machine.run_append x y) z

theorem flip_rem (x acc buf : Tape) :
    machine.run (x.length + 1) (flip true, ⟨x, acc, buf, []⟩) =
      some (trim true, ⟨[], x.reverse ++ acc, buf, []⟩) := by
  induction x generalizing acc with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: acc)

theorem flip_quot (x acc dst : Tape) :
    machine.run (x.length + 1) (flip false, ⟨[], acc, x, dst⟩) =
      some (trim false, ⟨[], x.reverse ++ acc, [], dst⟩) := by
  induction x generalizing acc with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: acc)

theorem emit_run (m : Bool) (buf rev dst : Tape) (k : Nat) :
    machine.run (rev.length + 1) (emit m, ⟨List.replicate k true, rev, buf, dst⟩) =
      some (prefixBits m, ⟨List.replicate (k + rev.length) true, [], buf,
        false :: (rev.reverse ++ dst)⟩) := by
  induction rev generalizing k dst with
  | nil => rfl
  | cons b rev ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Control.run, show k + (rev.length + 1) = k + 1 + rev.length by omega]
    exact ih (b :: dst) (k+1)

theorem prefix_run (m : Bool) (buf : Tape) (k : Nat) (dst : Tape) :
    machine.run (k+1) (prefixBits m, ⟨List.replicate k true, [], buf, dst⟩) =
      some (if m then flip false else done, ⟨[], [], buf, List.replicate k true ++ dst⟩) := by
  induction k generalizing dst with
  | zero => rfl
  | succ k ih =>
    rw [show List.replicate (k+1) true ++ dst = List.replicate k true ++ true :: dst by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append],
      List.replicate_succ, Control.run]
    exact ih (true :: dst)

theorem trim_run (m : Bool) (buf rev dst : Tape) :
    ∃ t ≤ 2 * rev.length + 4, machine.run t (trim m, ⟨[], rev, buf, dst⟩) =
      some (if m then flip false else done, ⟨[], [], buf, field (value rev.reverse) ++ dst⟩) := by
  induction rev with
  | nil => exact ⟨4, Nat.le_refl _, rfl⟩
  | cons b rev ih =>
    rw [List.reverse_cons, List.length_cons]
    cases b with
    | false =>
      obtain ⟨t, ht, h⟩ := ih
      rw [value_snoc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      exact ⟨t+1, by omega, h⟩
    | true =>
      rw [field_true, List.length_reverse, unary, List.append_assoc, List.append_assoc,
        List.singleton_append, List.append_assoc, List.singleton_append]
      have h := emit_run m buf rev (true :: dst) 1
      rw [Nat.add_comm 1] at h
      have g := prefix_run m buf (rev.length+1) (false :: (rev.reverse ++ true :: dst))
      refine ⟨rev.length+1 + (rev.length+1+1) + 1, by omega, ?_⟩
      rw [Control.run]
      exact machine.run_append h g

theorem finish (r q : Tape) :
    ∃ t ≤ 3 * (r.length + q.length) + 10, machine.Halts t (flip true, ⟨r,[],q,[]⟩)
      (output (value q) (value r)) := by
  have a := flip_rem r [] q
  obtain ⟨t, ht, b⟩ := trim_run true q r.reverse []
  have c := flip_quot q [] (field (value r))
  obtain ⟨u, hu, d⟩ := trim_run false [] q.reverse (field (value r))
  rw [List.append_nil] at a c
  rw [List.length_reverse] at ht hu
  simp only [↓reduceIte, Bool.false_eq_true, List.reverse_reverse, List.append_nil] at b d
  exact ⟨_, by omega, machine.run_append (machine.run_append a b) (machine.run_append c d), rfl⟩

theorem divide_fields (a b : Nat) :
    ∃ t ≤ digits a * (6 * (digits b + digits a) + 4) + 10 * digits a + 7 * digits b + 18,
      machine.Halts t (input a b) (output (a/b) (a%b)) := by
  obtain ⟨t, r, q, h, ht, hr, hq, er, eq⟩ := divide_raw (raw a) (raw b)
  simp only [length_raw, value_raw] at ht hr hq er eq
  obtain ⟨u, hu, f⟩ := finish r q
  rw [er, eq] at f
  exact ⟨_, by omega, machine.run_append (machine.run_append (prepare a b) h) f.1, f.2⟩

def time (s : Nat) := s * (3*s) + 10*s + 16

theorem time_mono {s t : Nat} (h : s ≤ t) : time s ≤ time t := by
  have := Nat.mul_le_mul h (Nat.mul_le_mul_left 3 h)
  unfold time
  omega

theorem run_control (a b : Nat) :
    let s := (field a ++ field b).length
    ∃ t, 2*t ≤ time s ∧ machine.Halts t (input a b) (output (a/b) (a%b)) := by
  intro s
  have hs : s = 2 * (digits a + digits b) + 2 := by
    unfold s
    rw [List.length_append, length_field, length_field]
    omega
  obtain ⟨t, ht, h⟩ := divide_fields a b
  have hm := Nat.mul_le_mul (show 2 * digits a ≤ s by omega)
    (show 6 * (digits b + digits a) + 4 ≤ 3 * s by omega)
  rw [Nat.mul_assoc] at hm
  exact ⟨t, by rw [time]; omega, h⟩

theorem run_tapes (a b : Nat) :
    let s := (field a ++ field b).length
    ∃ t ≤ time s, (compile machine).Halts t
      (setup (input a b)) (setup (output (a/b) (a%b))) := by
  obtain ⟨t, ht, h⟩ := run_control a b
  exact ⟨_, ht, simulate _ h⟩

/-- Division as a subroutine above arbitrary data on all four tapes.
The bound is independent of the saved data. -/
theorem framed (a b : Nat) (saved : Four Tape) :
    let s := (field a ++ field b).length
    ∃ t ≤ 4 * time s + 4, (compile (Frame.machine machine)).Halts t
      (setup (Frame.initial (input a b) saved))
      (setup (Frame.final (output (a/b) (a%b)) saved)) := by
  obtain ⟨t, ht, h⟩ := run_control a b
  exact ⟨_, by omega, Frame.simulate_tapes _ h saved⟩

/-- A common input, output, time and space contract for quotient and remainder.
The space bound counts the occupied span of every tape at every prefix,
including prefixes ending halfway through a simulated stack transition. -/
theorem computes (a b : Nat) :
    let s := (field a ++ field b).length
    let tm := compile machine
    ∃ t ≤ time s, tm.Halts t (setup (input a b)) (setup (output (a/b) (a%b))) ∧
      ∀ k ≤ t, ∀ z, tm.run k (setup (input a b)) = some z →
        space z.2 ≤ s + 4 * time s + 4 := by
  intro s tm
  obtain ⟨t, ht, h⟩ := run_tapes a b
  refine ⟨t, ht, h, ?_⟩
  intro k hk z hz
  have hspace := tm.run_space hz
  simp only [input, setup, space, layout, span_strip, List.length_nil] at hspace
  unfold space s
  omega

end IntervalSums.Machine.Division
