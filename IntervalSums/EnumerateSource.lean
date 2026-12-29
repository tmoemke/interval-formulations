/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateTags
public import IntervalSums.EnumerateGap
public import IntervalSums.EnumerateCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating every source and candidate transition

The two external lists enumerate automaton states and letters.
A branch is represented by an optional pair with optional second
member. No check enumerates a rank interval.
-/
namespace IntervalSums.Enumerate
open Enumeration Ordinary Protocol

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

variable {n H D m R : ℕ} {S A : Type}

/-- An explicit finite list given in the input. Reading each entry costs
one visit, without any assumptions on the cost of constructing the input. -/
structure Input (α : Type) where
  data : List α
  nodup : data.Nodup
  complete : ∀ a, a ∈ data

def Input.read {α : Type} (x : Input α) : Enumeration α :=
  ⟨x.data,x.data.length,x.nodup,x.complete⟩

def Input.fin (s : ℕ) : Input (Fin s) :=
  ⟨List.finRange s,List.nodup_finRange s,List.mem_finRange⟩

private def state (p : Payload n H D S) : State n H D S :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩

private theorem state_bij : Function.Bijective (state (n:=n) (H:=H) (D:=D) (S:=S)) :=
  ⟨fun _ _ h => congrArg State.code h,fun v => ⟨v.code,rfl⟩⟩

def states (n H : ℕ) (hD : 0 < D) (s : Input S) : Enumeration (State n H D S) :=
  let g := gaps H hD
  let c := fins (n+1)
  let a := s.read
  ((fins (H+2)).prod (c.prod (c.prod (a.prod (a.prod (g.prod g)))))).map state state_bij

private def action : Option (Option (Option (Fin n × A))) → Move n A
  | none => .stop
  | some none => .left
  | some (some none) => .right
  | some (some (some (i,a))) => .take i a

private theorem action_bij : Function.Bijective (action (n:=n) (A:=A)) := by
  constructor
  · rintro (_|(_|(_|⟨_,_⟩))) (_|(_|(_|⟨_,_⟩))) <;> simp [action]
  rintro (_|_|_|⟨i,a⟩)
  · exact ⟨none,rfl⟩
  · exact ⟨some none,rfl⟩
  · exact ⟨some (some none),rfl⟩
  exact ⟨some (some (some (i,a))),rfl⟩

def actions (n : ℕ) (a : Input A) : Enumeration (Move n A) :=
  ((fins n).prod a.read).option.option.option.map action action_bij

private def branch : Option (S × Option S) → Flow.Branch S
  | none => .leaf
  | some (s,none) => .unary s
  | some (s,some t) => .split s t

private theorem branch_bij : Function.Bijective (branch (S:=S)) := by
  constructor
  · rintro (_|⟨_,_|_⟩) (_|⟨_,_|_⟩) <;> simp [branch]
  rintro (_|s|⟨s,t⟩)
  · exact ⟨none,rfl⟩
  · exact ⟨some (s,none),rfl⟩
  exact ⟨some (s,some t),rfl⟩

def branches (s : Enumeration S) : Enumeration (Flow.Branch S) :=
  (s.prod s.option).option.map branch branch_bij

abbrev Candidate (n H D m : ℕ) (S A : Type) :=
  (State n H D S × Move n A × Flow.Branch (State n H D S)) ×
    Option (Tag n m) × Option (Tag n m) × Option (Tag n m)

def sources (n H m : ℕ) (hD : 0 < D) (s : Input S) :
    Enumeration (Decorated.State n H D S (Tag n m)) :=
  (states n H hD s).prod (tags n m).option

def candidates (n H m : ℕ) (hD : 0 < D) (s : Input S) (a : Input A) :
    Enumeration (Candidate n H D m S A) :=
  let v := states n H hD s
  let t := (tags n m).option
  (v.prod ((actions n a).prod (branches v))).prod (t.prod (t.prod t))

end IntervalSums.Enumerate
