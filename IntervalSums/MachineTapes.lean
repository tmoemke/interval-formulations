/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the binary stack programs to four-tape Turing machines

Each head reads a bit or the blank symbol, writes one symbol, then moves at
most one square. The four tapes are two-way infinite. In their finite list
representation we omit blank tails beyond the represented part. Neither a
list nor a head position is available to the transition function.

One stack instruction takes exactly two tape steps, including simultaneous
pushes and pops. The first step moves the heads, the second writes the bits
to push. At most 81 possible four-tuples of pending writes are needed.
-/
namespace IntervalSums.Machine.Multitape
open Fields

abbrev Cell := Option Bool

inductive Motion where
  | left
  | right
  | stay
  deriving DecidableEq, Repr

structure Action where
  write : Cell
  motion : Motion
  deriving DecidableEq, Repr

/-- The immediate neighbor is at the head of each list. -/
structure Strip where
  left : List Cell
  read : Cell
  right : List Cell
  deriving DecidableEq, Repr

def extend (s : Cell) (xs : List Cell) : List Cell :=
  match s, xs with
  | none, [] => []
  | _, _ => s :: xs

def move (a : Action) (s : Strip) : Strip :=
  match a.motion with
  | .left => ⟨s.left.tail, s.left.headD none, extend a.write s.right⟩
  | .right => ⟨extend a.write s.left, s.right.headD none, s.right.tail⟩
  | .stay => ⟨s.left, a.write, s.right⟩

abbrev Layout := Four Strip

def readAll (s : Layout) : Four Cell :=
  ⟨s.src.read, s.width.read, s.buf.read, s.dst.read⟩

def moveAll (a : Four Action) (s : Layout) : Layout :=
  ⟨move a.src s.src, move a.width s.width, move a.buf s.buf, move a.dst s.dst⟩

structure TM (Q : Type) where
  enumerate : Unit → List Q
  complete : ∀ q, q ∈ enumerate ()
  instruction : Q → Four Cell → Option (Q × Four Action)

/-- Enumeration certifies finiteness. Delay constructing the list until
it is requested, since a run uses only the transition function. -/
def TM.states {Q : Type} (p : TM Q) := p.enumerate ()

namespace TM
variable {Q : Type} (p : TM Q)

def step (x : Q × Layout) : Option (Q × Layout) :=
  (p.instruction x.1 (readAll x.2)).map (fun i => (i.1, moveAll i.2 x.2))

def run : Nat → Q × Layout → Option (Q × Layout)
  | 0, x => some x
  | n+1, x => (p.step x).bind (run n)

def Halts (n : Nat) (x y : Q × Layout) : Prop :=
  p.run n x = some y ∧ p.step y = none

end TM

/-- The top bit sits under the head. All cells to its left are blank. -/
def strip (xs : Tape) : Strip := ⟨[], xs.head?, xs.tail.map some⟩

def layout (s : Four Tape) : Layout :=
  ⟨strip s.src, strip s.width, strip s.buf, strip s.dst⟩

def first : Op → Cell → Action
  | .stay, b => ⟨b, .stay⟩
  | .pop, _ => ⟨none, .right⟩
  | .push _, b => ⟨b, .left⟩

def pending : Op → Cell
  | .push b => some b
  | _ => none

def second (p b : Cell) : Action := ⟨p.or b, .stay⟩

theorem pair_correct (op : Op) (xs : Tape) :
    let s := move (first op xs.head?) (strip xs)
    move (second (pending op) s.read) s = strip (op.exec xs) := by
  cases op <;> cases xs with
  | nil => rfl
  | cons b xs => cases xs <;> rfl

def firstAll (a : Four Op) (b : Four Cell) : Four Action :=
  ⟨first a.src b.src, first a.width b.width, first a.buf b.buf, first a.dst b.dst⟩

def pendingAll (a : Four Op) : Four Cell :=
  ⟨pending a.src, pending a.width, pending a.buf, pending a.dst⟩

def secondAll (a b : Four Cell) : Four Action :=
  ⟨second a.src b.src, second a.width b.width, second a.buf b.buf, second a.dst b.dst⟩

theorem two_moves (a : Four Op) (s : Four Tape) :
    let z := moveAll (firstAll a (heads s)) (layout s)
    moveAll (secondAll (pendingAll a) (readAll z)) z = layout (applyOps a s) := by
  dsimp only [firstAll, heads, layout, moveAll, secondAll, pendingAll, readAll, applyOps]
  rw [Four.mk.injEq]
  exact ⟨pair_correct a.src s.src, pair_correct a.width s.width,
    pair_correct a.buf s.buf, pair_correct a.dst s.dst⟩

variable {Q : Type}

inductive Phase (Q : Type) where
  | start (q : Q)
  | finish (q : Q) (p : Four Cell)
  deriving DecidableEq, Repr

def symbols : List Cell := [none, some false, some true]

theorem symbol_mem (s : Cell) : s ∈ symbols := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

def patterns : List (Four Cell) :=
  symbols.flatMap fun a => symbols.flatMap fun b =>
    symbols.flatMap fun c => symbols.map fun d => ⟨a,b,c,d⟩

theorem patterns_complete (x : Four Cell) : x ∈ patterns := by
  exact List.mem_flatMap.mpr ⟨x.src, symbol_mem _,
    List.mem_flatMap.mpr ⟨x.width, symbol_mem _,
      List.mem_flatMap.mpr ⟨x.buf, symbol_mem _,
        List.mem_map.mpr ⟨x.dst, symbol_mem _, rfl⟩⟩⟩⟩

def compile (p : Control Q) : TM (Phase Q) where
  enumerate _ := p.states.map Phase.start ++
    p.states.flatMap (fun q => patterns.map (Phase.finish q))
  complete q := by
    cases q with
    | start v => exact List.mem_append_left _ (List.mem_map.mpr ⟨v,p.complete v,rfl⟩)
    | finish v h =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨v,p.complete v,List.mem_map.mpr ⟨h, patterns_complete _, rfl⟩⟩)
  instruction q h :=
    match q with
    | .start v => (p.instruction v h).map fun a =>
        (.finish a.1 (pendingAll a.2), firstAll a.2 h)
    | .finish v a => some (.start v, secondAll a h)

def setup (x : Config Q) : Phase Q × Layout := (.start x.1, layout x.2)


theorem states_length (p : Control Q) :
    (compile p).states.length = p.states.length * 82 := by
  have count (qs : List Q) :
      (qs.flatMap fun q => patterns.map (Phase.finish q)).length = qs.length * 81 := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        show patterns.length = 81 by decide, List.length_cons]
      omega
  change (p.states.map Phase.start ++
      p.states.flatMap fun q => patterns.map (Phase.finish q)).length = _
  rw [List.length_append, List.length_map, count]
  omega

theorem step_pair (p : Control Q) {x y : Config Q} (h : p.step x = some y) :
    (compile p).run 2 (setup x) = some (setup y) := by
  obtain ⟨q,s⟩ := x
  change Option.map (fun i : Q × Four Op => (i.1,applyOps i.2 s))
    (p.instruction q (heads s)) = some y at h
  cases hq : p.instruction q (heads s) with
  | none => rw [hq] at h; contradiction
  | some a =>
    obtain ⟨q',ops⟩ := a
    rw [hq, Option.map_some,Option.some.injEq] at h
    subst y
    have e : (compile p).step (setup (q,s)) =
        some (Phase.finish q' (pendingAll ops), moveAll (firstAll ops (heads s)) (layout s)) := by
      change Option.map (fun i : Phase Q × Four Action => (i.1, moveAll i.2 (layout s)))
        ((p.instruction q (heads s)).map fun a =>
          (Phase.finish a.1 (pendingAll a.2), firstAll a.2 (heads s))) = _
      rw [hq]
      rfl
    rw [TM.run,e,Option.bind_some]
    let z := moveAll (firstAll ops (heads s)) (layout s)
    change some (Phase.start q', moveAll (secondAll (pendingAll ops) (readAll z)) z) =
      some (Phase.start q',layout (applyOps ops s))
    exact congrArg (fun l => some (Phase.start q', l)) (two_moves ops s)

theorem TM.run_add (tm : TM Q) (n m : Nat) (x : Q × Layout) :
    tm.run (n+m) x = (tm.run n x).bind (tm.run m) := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add, TM.run, Option.bind_some]
  | succ n ih =>
    rw [Nat.succ_add, TM.run, TM.run, Option.bind_assoc]
    cases tm.step x with
    | none => rfl
    | some y => exact ih y

theorem simulate_run (p : Control Q) {n : Nat} {x y : Config Q} (h : p.run n x = some y) :
    (compile p).run (2*n) (setup x) = some (setup y) := by
  induction n generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    rw [e]
    rfl
  | succ n ih =>
    rw [Control.run] at h
    obtain ⟨x', e, hx⟩ := Option.bind_eq_some_iff.mp h
    rw [Nat.mul_succ, Nat.add_comm _ 2, TM.run_add, step_pair p e, Option.bind_some]
    exact ih hx

/-- Clean halting is preserved, including the exact number of transitions. -/
theorem simulate (p : Control Q) {n : Nat} {x y : Config Q} (h : p.Halts n x y) :
    (compile p).Halts (2*n) (setup x) (setup y) := by
  refine ⟨simulate_run p h.1, ?_⟩
  have e := h.2
  rw [Control.step, Option.map_eq_none_iff] at e
  change Option.map (fun i : Phase Q × Four Action => (i.1, moveAll i.2 (layout y.2)))
    ((p.instruction y.1 (heads y.2)).map fun a =>
      (Phase.finish a.1 (pendingAll a.2), firstAll a.2 (heads y.2))) = none
  rw [e]
  rfl

/-- Each represented cell counts, including internal blanks and the scanned cell. -/
def Strip.span (s : Strip) : Nat := s.left.length + 1 + s.right.length

theorem span_strip (xs : Tape) : (strip xs).span = max xs.length 1 := by
  simp [Strip.span, strip]
  omega

theorem extend_le (s : Cell) (xs : List Cell) : (extend s xs).length ≤ xs.length + 1 := by
  cases s <;> cases xs <;> simp [extend]

theorem move_span (a : Action) (s : Strip) :
    (move a s).span ≤ s.span + 1 := by
  have hl := extend_le a.write s.left
  have hr := extend_le a.write s.right
  cases m : a.motion <;> simp only [move, m, Strip.span, List.length_tail] <;> omega

/-- Total represented cells across all four tapes. -/
def space (s : Layout) : Nat := s.src.span + s.width.span + s.buf.span + s.dst.span

theorem moveAll_space (a : Four Action) (s : Layout) :
    space (moveAll a s) ≤ space s + 4 := by
  have i := move_span a.src s.src
  have j := move_span a.width s.width
  have k := move_span a.buf s.buf
  have l := move_span a.dst s.dst
  dsimp only [space, moveAll]
  omega

/-- Applies to every prefix of a run, including an unfinished two-step instruction. -/
theorem TM.run_space (p : TM Q) {x y : Q × Layout} {n : Nat}
    (h : p.run n x = some y) : space y.2 ≤ space x.2 + 4*n := by
  induction n generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    simp [e]
  | succ n ih =>
    rw [TM.run] at h
    obtain ⟨x', e, hx⟩ := Option.bind_eq_some_iff.mp h
    have hs : space x'.2 ≤ space x.2 + 4 := by
      rw [TM.step] at e
      obtain ⟨a, _, he⟩ := Option.map_eq_some_iff.mp e
      rw [← he]
      exact moveAll_space a.2 x.2
    have := ih hx
    omega

end IntervalSums.Machine.Multitape
