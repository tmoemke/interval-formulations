/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Running a subroutine above arbitrary saved data

Encode each active bit by a one followed by the bit. A zero in the marker
position separates the active stack from the saved suffix. The compiler
below runs any four-stack control in this representation. It need not know
the lengths of the saved suffixes, and none of their bits is inspected.

One step reads the markers. The next reads active bits and performs pops
or restores the markers. The last two perform pushes, payload before marker.
Detecting a halt and restoring the markers takes another two steps.
-/
namespace IntervalSums.Machine.Frame
open Fields Multitape

def encode : Tape → Tape → Tape
  | [], tail => false :: tail
  | b::bs, tail => true :: b :: encode bs tail

@[simp] theorem length_encode (xs tail : Tape) :
    (encode xs tail).length = 2 * xs.length + 1 + tail.length := by
  induction xs with
  | nil => simp [encode, Nat.add_comm]
  | cons b xs ih => simp only [encode, List.length_cons, ih]; omega

def map {α β : Type} (f : α → β) (x : Four α) : Four β :=
  ⟨f x.src, f x.width, f x.buf, f x.dst⟩

def zip {α β γ : Type} (f : α → β → γ) (x : Four α) (y : Four β) : Four γ :=
  ⟨f x.src y.src, f x.width y.width, f x.buf y.buf, f x.dst y.dst⟩

def inspect : Cell → Op
  | some true => .pop
  | _ => .stay

def top : Cell → Cell → Cell
  | some true, b => b
  | _, _ => none

def resolve : Cell → Op → Op
  | some true, .pop => .pop
  | some true, _ => .push true
  | _, _ => .stay

def payload : Cell → Op
  | none => .stay
  | some b => .push b

def marker : Cell → Op
  | none => .stay
  | some _ => .push true

theorem inspect_one (xs tail : Tape) :
    let a := encode xs tail
    top a.head? ((inspect a.head?).exec a).head? = xs.head? := by
  cases xs <;> rfl

theorem resolve_one (xs tail : Tape) (op : Op) :
    let a := encode xs tail
    let b := (inspect a.head?).exec a
    let c := (resolve a.head? op).exec b
    let d := (payload (pending op)).exec c
    (marker (pending op)).exec d = encode (op.exec xs) tail := by
  cases xs <;> cases op <;> rfl

theorem restore_one (xs tail : Tape) :
    let a := encode xs tail
    (resolve a.head? .stay).exec ((inspect a.head?).exec a) = a := by
  cases xs <;> rfl

def framed (s r : Four Tape) := zip encode s r
def flags (s r : Four Tape) := heads (framed s r)
def exposed (s r : Four Tape) := applyOps (map inspect (flags s r)) (framed s r)

theorem tops (s r : Four Tape) :
    zip top (flags s r) (heads (exposed s r)) = heads s := by
  rw [zip, heads, Four.mk.injEq]
  exact ⟨inspect_one s.src r.src, inspect_one s.width r.width,
    inspect_one s.buf r.buf, inspect_one s.dst r.dst⟩

theorem restore (s r : Four Tape) :
    applyOps (map (fun h => resolve h .stay) (flags s r)) (exposed s r) = framed s r := by
  rw [applyOps, framed, zip, Four.mk.injEq]
  exact ⟨restore_one s.src r.src, restore_one s.width r.width,
    restore_one s.buf r.buf, restore_one s.dst r.dst⟩

theorem process (s r : Four Tape) (a : Four Op) :
    let c := applyOps (zip resolve (flags s r) a) (exposed s r)
    let d := applyOps (map payload (pendingAll a)) c
    applyOps (map marker (pendingAll a)) d = framed (applyOps a s) r := by
  dsimp only [applyOps, framed, zip]
  rw [Four.mk.injEq]
  exact ⟨resolve_one s.src r.src a.src, resolve_one s.width r.width a.width,
    resolve_one s.buf r.buf a.buf, resolve_one s.dst r.dst a.dst⟩

inductive State (Q : Type) where
  | start (q : Q)
  | read (q : Q) (h : Four Cell)
  | write (q : Q) (h : Four Cell)
  | mark (q : Q) (h : Four Cell)
  | stop (q : Q)
  deriving DecidableEq, Repr

open State
variable {Q : Type}

def states (q : Q) := [start q, stop q] ++ patterns.map (read q) ++
  patterns.map (write q) ++ patterns.map (mark q)

def machine (p : Control Q) : Control (State Q) where
  enumerate _ := p.states.flatMap states
  complete v := by
    apply List.mem_flatMap.mpr
    cases v with
    | start q | stop q => exact ⟨q, p.complete q, by simp [states]⟩
    | read q h | write q h | mark q h =>
      exact ⟨q, p.complete q, by simp [states, patterns_complete]⟩
  instruction q h :=
    match q with
    | .start v => some (.read v h, map inspect h)
    | .read v f =>
      match p.instruction v (zip top f h) with
      | none => some (.stop v, map (fun b => resolve b .stay) f)
      | some (v',a) => some (.write v' (pendingAll a), zip resolve f a)
    | .write v f => some (.mark v f, map payload f)
    | .mark v f => some (.start v, map marker f)
    | .stop _ => none

def initial (x : Config Q) (r : Four Tape) : Config (State Q) := (start x.1, framed x.2 r)
def final (y : Config Q) (r : Four Tape) : Config (State Q) := (stop y.1, framed y.2 r)

theorem read_step (p : Control Q) (q : Q) (s r : Four Tape) :
    (machine p).step (read q (flags s r), exposed s r) =
      some (match p.instruction q (heads s) with
      | none => (stop q, framed s r)
      | some (q',a) =>
          (write q' (pendingAll a), applyOps (zip resolve (flags s r) a) (exposed s r))) := by
  change Option.map (fun i : State Q × Four Op => (i.1, applyOps i.2 (exposed s r)))
    (match p.instruction q (zip top (flags s r) (heads (exposed s r))) with
      | none => some (.stop q, map (fun b => resolve b .stay) (flags s r))
      | some (v',a) => some (.write v' (pendingAll a), zip resolve (flags s r) a)) = _
  rw [tops]
  cases p.instruction q (heads s) with
  | none =>
    exact congrArg (fun z => some (stop q, z)) (restore s r)
  | some a => cases a; rfl

theorem one_step (p : Control Q) {x y : Config Q} (h : p.step x = some y) (r : Four Tape) :
    (machine p).run 4 (initial x r) = some (initial y r) := by
  obtain ⟨q,s⟩ := x
  change Option.map (fun i : Q × Four Op => (i.1, applyOps i.2 s))
    (p.instruction q (heads s)) = some y at h
  obtain ⟨⟨q',a⟩, e, he⟩ := Option.map_eq_some_iff.mp h
  subst y
  change (machine p).run 3 (read q (flags s r), exposed s r) = _
  rw [Control.run, read_step, e, Option.bind_some]
  exact congrArg (fun z => some (start q', z)) (process s r a)

/-- Saved data may be different on all four stacks. -/
theorem simulate (p : Control Q) {n : Nat} {x y : Config Q} (h : p.Halts n x y) (r : Four Tape) :
    (machine p).Halts (4*n+2) (initial x r) (final y r) := by
  refine ⟨?_, rfl⟩
  induction n generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h.1
    subst x
    have hh := h.2
    rw [Control.step, Option.map_eq_none_iff] at hh
    change (machine p).run 1 (read y.1 (flags y.2 r), exposed y.2 r) = _
    rw [Control.run, read_step, hh]
    rfl
  | succ n ih =>
    have hh := h.1
    rw [Control.run] at hh
    obtain ⟨x',e,hx⟩ := Option.bind_eq_some_iff.mp hh
    rw [show 4*(n+1)+2 = 4+(4*n+2) by omega]
    exact (machine p).run_append (one_step p e r) (ih ⟨hx,h.2⟩)

theorem simulate_tapes (p : Control Q) {n : Nat} {x y : Config Q}
    (h : p.Halts n x y) (r : Four Tape) :
    (compile (machine p)).Halts (8*n+4) (setup (initial x r)) (setup (final y r)) := by
  rw [show 8*n+4 = 2*(4*n+2) by omega]
  exact Multitape.simulate _ (simulate p h r)

end IntervalSums.Machine.Frame
