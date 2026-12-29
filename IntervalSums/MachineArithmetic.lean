/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineMul
public import IntervalSums.MachineSubtract
public import IntervalSums.MachineFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arithmetic on two consecutive canonical fields

A single four-stack control reads its two inputs, places the operands on the
arithmetic stacks and writes the canonical field of the result. The choices
are addition, truncated subtraction, strict comparison and multiplication. Calling a submachine reuses its finite control, one
transition for one transition. No submachine call is a primitive operation.
-/

namespace IntervalSums.Machine
open Fields

namespace Fields.Control

/-- An instruction-preserving embedding of finite controls preserves every
successful run, including its length. -/
theorem lift_run {Q R : Type} (p : Control Q) (q : Control R) (f : Q → R)
    (e : ∀ s h s' ops, p.instruction s h = some (s', ops) →
      q.instruction (f s) h = some (f s', ops))
    {n : Nat} {s s' : Q} {x y : Four Tape} (h : p.run n (s, x) = some (s', y)) :
    q.run n (f s, x) = some (f s', y) := by
  induction n generalizing s x with
  | zero =>
    rw [run, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
    rfl
  | succ n ih =>
    rw [run] at h ⊢
    obtain ⟨⟨t,z⟩, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    change (p.instruction s (heads x)).map
      (fun i => (i.1, applyOps i.2 x)) = some (t,z) at ht
    obtain ⟨⟨u,ops⟩, hu, he⟩ := Option.map_eq_some_iff.mp ht
    rw [Prod.mk.injEq] at he
    change u = t ∧ applyOps ops x = z at he
    rw [← he.1, ← he.2] at hz
    have hg : q.step (f s,x) = some (f u, applyOps ops x) := by
      change (q.instruction (f s) (heads x)).map
        (fun i => (i.1, applyOps i.2 x)) = some _
      rw [e _ _ _ _ hu]
      rfl
    rw [hg, Option.bind_some]
    exact ih hz

end Fields.Control

namespace Arithmetic
open Binary hiding add pack

inductive Kind where
  | add
  | sub (compareOnly : Bool)
  | mul
  deriving DecidableEq, Repr

inductive State where
  | header (first : Bool)
  | readBody (first : Bool)
  | emit (first : Bool)
  | moveOut
  | moveIn
  | add (q : AddState)
  | sub (compareOnly : Bool) (q : SubState)
  | mul (q : MulState)
  | clear
  | reverseSum
  | reverseProduct
  | pack (q : PackState)
  deriving DecidableEq, Repr

open State

def enter : Kind → State
  | .add => add (.scan false)
  | .sub cmp => sub cmp (.scan false)
  | .mul => mul .start

def out : Kind → State
  | .add | .sub _ => reverseSum
  | .mul => reverseProduct

def idle : Four Op := ⟨.stay, .stay, .stay, .stay⟩

def call {Q : Type} (f : Q → State) (p : Control Q) (s : Q)
    (h : Four (Option Bool)) (next : Option (State × Four Op)) :=
  match p.instruction s h with
  | some (t, ops) => some (f t, ops)
  | none => next

def machine (op : Kind) : Control State where
  enumerate _ := [header true, header false, readBody true, readBody false, emit true, emit false,
    moveOut, moveIn, clear, reverseSum, reverseProduct] ++
    (subtractor false).states.map (sub false) ++ (subtractor true).states.map (sub true) ++
    adder.states.map add ++ multiplier.states.map mul ++ packer.states.map pack
  complete q := by
    cases q with
    | header b | readBody b | emit b => cases b <;> decide
    | sub c q =>
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      cases c
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem ((subtractor false).complete q)))
      · exact List.mem_append_right _ (List.mem_map_of_mem ((subtractor true).complete q))
    | add q =>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (adder.complete q))))
    | mul q =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (multiplier.complete q)))
    | pack q => exact List.mem_append_right _ (List.mem_map_of_mem (packer.complete q))
    | _ => decide
  instruction q h :=
    match q with
    | .header first => h.src.map (fun b =>
        (if b then header first else readBody first, ⟨.pop, save b true, .stay, .stay⟩))
    | .readBody first =>
      match h.width with
      | some _ => h.src.map (fun b => (readBody first, ⟨.pop, .pop, .push b, .stay⟩))
      | none => some (emit first, idle)
    | .emit first =>
      match h.buf with
      | some b => some (emit first, ⟨.stay, save (!first) b, .pop, save first b⟩)
      | none => some (if first then header false else moveOut, idle)
    | .moveOut =>
      match h.dst with
      | some b => some (moveOut, ⟨.stay, .stay, .push b, .pop⟩)
      | none => some (moveIn, idle)
    | .moveIn =>
      match h.buf with
      | some b => some (moveIn, ⟨.push b, .stay, .pop, .stay⟩)
      | none => some (enter op, idle)
    | .sub c s => call (sub c) (subtractor c) s h (some (reverseSum, idle))
    | .add s => call add adder s h (some (reverseSum, idle))
    | .mul s => call mul multiplier s h (some (clear, idle))
    | .clear =>
      match h.src with
      | some _ => some (clear, ⟨.pop, .stay, .stay, .stay⟩)
      | none => some (reverseProduct, idle)
    | .reverseSum =>
      match h.dst with
      | some b => some (reverseSum, ⟨.stay, .stay, .push b, .pop⟩)
      | none => some (pack .trim, idle)
    | .reverseProduct =>
      match h.width with
      | some b => some (reverseProduct, ⟨.stay, .pop, .push b, .stay⟩)
      | none => some (pack .trim, idle)
    | .pack s => call pack packer s h none

variable (op : Kind)

theorem read_header (first : Bool) (n : Nat) (xs w dst : Tape) :
    (machine op).run (n+1) (header first, ⟨unary n ++ xs, w, [], dst⟩) =
      some (readBody first, ⟨xs, List.replicate n true ++ w, [], dst⟩) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by simp [unary, List.replicate_succ],
      show List.replicate (n+1) true ++ w = List.replicate n true ++ true :: w by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]]
    exact ih (true :: w)

theorem read_body (first : Bool) (bits xs buf dst : Tape) :
    (machine op).run (bits.length+1)
      (readBody first, ⟨bits ++ xs, List.replicate bits.length true, buf, dst⟩) =
      some (emit first, ⟨xs, [], bits.reverse ++ buf, dst⟩) := by
  induction bits generalizing buf with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      List.replicate_succ]
    exact ih (b :: buf)

theorem read_emit (first : Bool) (xs w buf dst : Tape) :
    (machine op).run (buf.length+1) (emit first, ⟨xs,w,buf,dst⟩) =
      some (if first then header false else moveOut,
        ⟨xs, kept (!first) buf.reverse ++ w, [], kept first buf.reverse ++ dst⟩) := by
  induction buf generalizing w dst with
  | nil => cases first <;> rfl
  | cons b buf ih =>
    rw [List.length_cons, List.reverse_cons]
    cases first
    · specialize ih (b :: w) dst
      simpa only [kept, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.singleton_append] using! ih
    · specialize ih w (b :: dst)
      simpa only [kept, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.singleton_append] using! ih

def raw (n : Nat) := word (digits n) n

theorem read_field (first : Bool) (n : Nat) (xs dst : Tape) :
    (machine op).run (3 * digits n + 3) (header first, ⟨field n ++ xs, [], [], dst⟩) =
      some (if first then header false else moveOut,
        ⟨xs, kept (!first) (raw n), [], kept first (raw n) ++ dst⟩) := by
  have a := read_header op first (digits n) (raw n ++ xs) [] dst
  have b := read_body op first (raw n) xs [] dst
  have c := read_emit op first xs [] (raw n).reverse dst
  have e : (raw n).length = digits n := length_word _ _
  rw [List.append_nil] at a
  rw [e, List.append_nil] at b
  rw [List.length_reverse, e, List.reverse_reverse, List.append_nil] at c
  rw [field, List.append_assoc, show 3 * digits n + 3 =
      digits n + 1 + (digits n + 1) + (digits n + 1) by omega]
  exact (machine op).run_append ((machine op).run_append a b) c

theorem move_out (x y buf : Tape) :
    (machine op).run (x.length+1) (moveOut, ⟨[], y, buf, x⟩) =
      some (moveIn, ⟨[], y, x.reverse ++ buf, []⟩) := by
  induction x generalizing buf with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: buf)

theorem move_in (buf y src : Tape) :
    (machine op).run (buf.length+1) (moveIn, ⟨src, y, buf, []⟩) =
      some (enter op, ⟨buf.reverse ++ src, y, [], []⟩) := by
  induction buf generalizing src with
  | nil => rfl
  | cons b buf ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: src)

theorem prepare (a b : Nat) :
    (machine op).run (5 * digits a + 3 * digits b + 8)
      (header true, ⟨field a ++ field b, [], [], []⟩) =
      some (enter op, ⟨raw a, raw b, [], []⟩) := by
  have x := read_field op true a (field b) []
  have y := read_field op false b [] (raw a)
  have f := move_out op (raw a) (raw b) []
  have g := move_in op (raw a).reverse (raw b) []
  simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, kept,
    List.append_nil, List.nil_append] at x y
  rw [List.append_nil] at f
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at g
  rw [show 5 * digits a + 3 * digits b + 8 =
      (3 * digits a + 3 + (3 * digits b + 3)) +
      ((raw a).length + 1 + ((raw a).length + 1)) by
        rw [raw, length_word]; omega]
  exact (machine op).run_append ((machine op).run_append x y) ((machine op).run_append f g)

theorem clear_mul (x z : Tape) :
    (machine op).run (x.length+1) (clear, ⟨x, z, [], []⟩) =
      some (reverseProduct, ⟨[], z, [], []⟩) := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

def result : Kind → Tape → Tape → Four Tape
  | .add, z, buf => ⟨[], [], buf, z⟩
  | .sub _, z, buf => ⟨[], [], buf, z⟩
  | .mul, z, buf => ⟨[], z, buf, []⟩

theorem reverse_result (z buf : Tape) :
    (machine op).run (z.length+1) (out op, result op z buf) =
      some (pack .trim, ⟨[], [], z.reverse ++ buf, []⟩) := by
  induction z generalizing buf with
  | nil => cases op <;> rfl
  | cons b z ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases op <;> exact ih (b :: buf)

theorem finish (z : Tape) :
    ∃ t ≤ 3 * z.length + 5, (machine op).Halts t (out op, result op z [])
      (pack .done, ⟨[], [], [], field (value z)⟩) := by
  have h := reverse_result op z []
  rw [List.append_nil] at h
  obtain ⟨t, ht, g⟩ := trim_run z.reverse []
  rw [List.length_reverse] at ht
  rw [List.reverse_reverse, List.append_nil] at g
  have f := packer.lift_run (machine op) pack (by
    intro s h s' ops he
    change call pack packer s h none = _
    rw [call, he]) g
  exact ⟨_, by omega, (machine op).run_append h f, rfl⟩

/-- The arithmetic kernel consumes both raw words and returns a canonical
field. There are exactly two input fields, so no length delimiter after
the second operand is needed. -/
theorem sum_run (x y : Tape) :
    ∃ t ≤ 5 * max x.length y.length + 11, (machine .add).Halts t
      (enter .add, ⟨x, y, [], []⟩) (pack .done, ⟨[], [], [], field (value x + value y)⟩) := by
  obtain ⟨h, e⟩ := Binary.add x y []
  rw [List.append_nil] at h
  have g := adder.lift_run (machine .add) add (by
    intro s h s' ops he
    change call add adder s h (some (reverseSum, idle)) = _
    rw [call, he]) h.1
  obtain ⟨t, ht, hfin, hs⟩ := finish .add (plus x y false)
  have f : (machine .add).run (t+1) (add .done, ⟨[], [], [], plus x y false⟩) =
      some (pack .done, ⟨[], [], [], field (value (plus x y false))⟩) := hfin
  have hl := length_plus x y false
  rw [← e]
  exact ⟨_, by omega, (machine .add).run_append g f, hs⟩

theorem sub_run (cmp : Bool) (x y : Tape) :
    ∃ t ≤ 5 * max x.length y.length + 11, (machine (.sub cmp)).Halts t
      (enter (.sub cmp), ⟨x, y, [], []⟩) (pack .done, ⟨[], [], [], field (value (minus cmp x y))⟩) := by
  have h := subtract cmp x y []
  rw [List.append_nil] at h
  have g := (subtractor cmp).lift_run (machine (.sub cmp)) (sub cmp) (by
    intro s h s' ops he
    change call (sub cmp) (subtractor cmp) s h (some (reverseSum, idle)) = _
    rw [call, he]) h.1
  obtain ⟨t, ht, hfin, hs⟩ := finish (.sub cmp) (minus cmp x y)
  have f : (machine (.sub cmp)).run (t+1) (sub cmp .done, ⟨[], [], [], minus cmp x y⟩) =
      some (pack .done, ⟨[], [], [], field (value (minus cmp x y))⟩) := hfin
  have hl := length_minus cmp x y
  exact ⟨_, by omega, (machine (.sub cmp)).run_append g f, hs⟩

theorem product_run (x y : Tape) :
    ∃ t ≤ y.length * (5 * x.length + 4 * y.length + 6) +
        4 * x.length + 6 * y.length + 8,
      (machine .mul).Halts t (enter .mul, ⟨x, y, [], []⟩)
        (pack .done, ⟨[], [], [], field (value x * value y)⟩) := by
  obtain ⟨h, e, hl, hu⟩ := multiply x y
  have g := multiplier.lift_run (machine .mul) mul (by
    intro s h s' ops he
    change call mul multiplier s h (some (clear, idle)) = _
    rw [call, he]) h.1
  obtain ⟨t, ht, hfin, hs⟩ := finish .mul (times x y)
  have f : (machine .mul).run (x.length+1+1) (mul .readBit, ⟨x, times x y, [], []⟩) =
      some (reverseProduct, ⟨[], times x y, [], []⟩) := clear_mul .mul x (times x y)
  rw [← e]
  exact ⟨_, by omega, (machine .mul).run_append ((machine .mul).run_append g f) hfin, hs⟩

def input (a b : Nat) : Config State := (header true, ⟨field a ++ field b, [], [], []⟩)
def output (c : Nat) : Config State := (pack .done, ⟨[], [], [], field c⟩)

theorem value_raw (a : Nat) : value (raw a) = a :=
  value_word (k := digits a) Nat.lt_log2_self

theorem length_raw (a : Nat) : (raw a).length = digits a := length_word _ _

/-- Linear time including decoding, the carry pass and canonical output. -/
theorem add_fields (a b : Nat) :
    ∃ t ≤ 10 * (digits a + digits b) + 19,
      (machine .add).Halts t (input a b) (output (a+b)) := by
  obtain ⟨t, ht, h, hs⟩ := sum_run (raw a) (raw b)
  rw [length_raw, length_raw] at ht
  rw [value_raw, value_raw] at h hs
  exact ⟨_, by omega, (machine .add).run_append (prepare .add a b) h, hs⟩

/-- With the comparison flag set we return zero or one, otherwise the
truncated difference. Both modes use exactly the same input convention. -/
theorem sub_fields (cmp : Bool) (a b : Nat) :
    ∃ t ≤ 10 * (digits a + digits b) + 19,
      (machine (.sub cmp)).Halts t (input a b)
        (output (if cmp then (decide (a < b)).toNat else a-b)) := by
  obtain ⟨t, ht, h, hs⟩ := sub_run cmp (raw a) (raw b)
  rw [length_raw, length_raw] at ht
  have e : value (minus cmp (raw a) (raw b)) =
      (if cmp then (decide (a < b)).toNat else a-b) := by
    cases cmp <;> simp [value_minus, value_less, value_raw]
  rw [e] at h hs
  exact ⟨_, by omega, (machine (.sub cmp)).run_append (prepare (.sub cmp) a b) h, hs⟩

/-- Quadratic time including decoding, all shift-and-add rounds and canonical output. -/
theorem mul_fields (a b : Nat) :
    ∃ t ≤ digits b * (5 * digits a + 4 * digits b + 6) + 9 * (digits a + digits b) + 16,
      (machine .mul).Halts t (input a b) (output (a*b)) := by
  obtain ⟨t, ht, h, hs⟩ := product_run (raw a) (raw b)
  rw [length_raw, length_raw] at ht
  rw [value_raw, value_raw] at h hs
  exact ⟨_, by omega, (machine .mul).run_append (prepare .mul a b) h, hs⟩

open Multitape

def eval : Kind → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub false, a, b => a - b
  | .sub true, a, b => (decide (a < b)).toNat
  | .mul, a, b => a * b

def time : Kind → Nat → Nat
  | .mul, s => s * (3*s) + 9*s + 14
  | .add, s | .sub _, s => 10*s + 18

/-- The time budget includes both unary headers in the input length.
Every successful step of the control compiles to two tape transitions. -/
theorem run_control (a b : Nat) :
    let s := (field a ++ field b).length
    ∃ t, 2*t ≤ time op s ∧ (machine op).Halts t (input a b) (output (eval op a b)) := by
  intro s
  have hs : s = 2 * (digits a + digits b) + 2 := by
    unfold s
    rw [List.length_append, length_field, length_field]
    omega
  cases op with
  | add =>
    obtain ⟨t, ht, h⟩ := add_fields a b
    exact ⟨t, by rw [time]; omega, h⟩
  | sub c =>
    obtain ⟨t, ht, h⟩ := sub_fields c a b
    exact ⟨t, by rw [time]; omega, by cases c <;> exact h⟩
  | mul =>
    obtain ⟨t, ht, h⟩ := mul_fields a b
    have hm := Nat.mul_le_mul (show 2 * digits b ≤ s by omega)
      (show 5 * digits a + 4 * digits b + 6 ≤ 3 * s by omega)
    rw [Nat.mul_assoc] at hm
    exact ⟨t, by rw [time]; omega, h⟩

theorem run_tapes (a b : Nat) :
    let s := (field a ++ field b).length
    ∃ t ≤ time op s, (compile (machine op)).Halts t
      (setup (input a b)) (setup (output (eval op a b))) := by
  obtain ⟨t, ht, h⟩ := run_control op a b
  exact ⟨_, ht, simulate _ h⟩

/-- Arithmetic as a subroutine above arbitrary data on all four tapes.
The bound is independent of the saved data. -/
theorem framed (a b : Nat) (saved : Four Tape) :
    let s := (field a ++ field b).length
    ∃ t ≤ 4 * time op s + 4, (compile (Frame.machine (machine op))).Halts t
      (setup (Frame.initial (input a b) saved))
      (setup (Frame.final (output (eval op a b)) saved)) := by
  obtain ⟨t, ht, h⟩ := run_control op a b
  exact ⟨_, by omega, Frame.simulate_tapes _ h saved⟩

/-- A common input, output, time and space contract for all four operations.
The space bound counts the occupied span of every tape at every prefix,
including prefixes ending halfway through a simulated stack transition. -/
theorem computes (a b : Nat) :
    let s := (field a ++ field b).length
    let tm := compile (machine op)
    ∃ t ≤ time op s, tm.Halts t (setup (input a b)) (setup (output (eval op a b))) ∧
      ∀ k ≤ t, ∀ z, tm.run k (setup (input a b)) = some z →
        space z.2 ≤ s + 4 * time op s + 4 := by
  intro s tm
  obtain ⟨t, ht, h⟩ := run_tapes op a b
  refine ⟨t, ht, h, ?_⟩
  intro k hk z hz
  have hspace := tm.run_space hz
  simp only [input, setup, space, layout, span_strip, List.length_nil] at hspace
  unfold space s
  omega

end Arithmetic
end IntervalSums.Machine
