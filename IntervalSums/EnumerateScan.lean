/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting state lookups in the acyclic solver

A table extends its predecessor by one key. Only the new entry is
computed. A lookup returns its value together with the number of keys
inspected, including one visit for the empty table on a miss. Each
insertion makes at most three such lookups. The remaining eight visits
allow one local price, two additions, two comparisons of values, a root
test, inspection of the child fields and construction of the new entry.
-/
namespace IntervalSums.Enumerate.Counted
open Flow Flow.System

variable {S T R : Type}

structure Table (S T R : Type) where
  lookup : S → Entry T R × ℕ
  answer : Entry T R
  visits : ℕ

def Table.read (tab : Table S T R) (s : S) := (tab.lookup s).1

variable (G : System S T) [Add R] (f : T → R)

def offer (tab : Table S T R) (t : T) : Entry T R × ℕ :=
  match G.kids t with
  | .leaf => (some (.leaf t,f t),0)
  | .unary s =>
    let u := tab.lookup s
    (match u.1 with
      | none => none
      | some (x,a) => some (.unary t x,f t + a),u.2)
  | .split s r =>
    let u := tab.lookup s
    let v := tab.lookup r
    (match u.1, v.1 with
      | some (x,a),some (y,b) => some (.split t x y,f t + (a+b))
      | _,_ => none,u.2+v.2)

theorem offer_eq (tab : Table S T R) (t : T) :
    (offer G f tab t).1 = G.offer f tab.read t := by
  unfold offer System.offer Table.read
  cases G.kids t <;> rfl

theorem offer_cost {tab : Table S T R} (t : T) {n : ℕ}
    (h : ∀ s, (tab.lookup s).2 ≤ n) : (offer G f tab t).2 ≤ 2*n := by
  unfold offer
  cases G.kids t with
  | leaf => exact Nat.zero_le _
  | unary s => exact (h s).trans (Nat.le_mul_of_pos_left _ (by decide))
  | split s r => rw [two_mul]; exact Nat.add_le_add (h s) (h r)

variable [LinearOrder R] [DecidableEq S] [DecidablePred G.root]

def insert (t : T) (tab : Table S T R) : Table S T R :=
  let v := offer G f tab t
  let old := tab.lookup (G.src t)
  let next := better v.1 old.1
  let read (s : S) :=
    if s = G.src t then (next,1) else
      let p := tab.lookup s
      (p.1,p.2+1)
  ⟨read,if G.root (G.src t) then better v.1 tab.answer else tab.answer,
    tab.visits + v.2 + old.2 + 8⟩

def scan (ts : List T) : Table S T R :=
  ts.foldr (insert G f) ⟨fun _ => (none,1),none,0⟩

theorem scan_eq (ts : List T) :
    (scan G f ts).read = (G.scan f ts).lookup ∧
    (scan G f ts).answer = (G.scan f ts).answer := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [show scan G f (t::ts) = insert G f t (scan G f ts) from rfl,scan_cons]
    constructor
    · funext s
      simp only [Table.read,insert,System.insert,Function.update_apply,offer_eq,← ih.1]
      split <;> rfl
    simp only [insert,System.insert,offer_eq,ih.1,ih.2]

theorem scan_cost (ts : List T) :
    (∀ s, ((scan G f ts).lookup s).2 ≤ ts.length + 1) ∧
    (scan G f ts).visits ≤ 8*(ts.length+1)^2 := by
  induction ts with
  | nil => exact ⟨fun _ => le_rfl,Nat.zero_le _⟩
  | cons t ts ih =>
    rw [show scan G f (t::ts) = insert G f t (scan G f ts) from rfl,List.length_cons]
    constructor
    · intro s
      simp only [insert]
      split
      · exact Nat.succ_pos _
      exact Nat.succ_le_succ (ih.1 s)
    simp only [insert]
    nlinarith [offer_cost G f t ih.1, ih.1 (G.src t), ih.2]

end IntervalSums.Enumerate.Counted
