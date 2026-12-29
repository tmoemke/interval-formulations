/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramAutomaton

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A materialized rational table with a counter

A sum first computes its terms and then reduces their values. Each
read of a table uses a linear scan with one key test and one addition
per cell. The operation count includes arithmetic and key tests.
An automaton coefficient costs one unit for multiplication in the
product automaton. No bound on rational bit costs is assumed here.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {X S T Q R : Type}

structure Work where
  val : ℚ
  ops : ℕ
  deriving Repr

namespace Work

def times (a b : Work) : Work := ⟨a.val * b.val, a.ops + b.ops + 1⟩

def sum [Fintype X] (f : X → Work) : Work :=
  let v := (univ : Finset X).val.map f
  ⟨(v.map val).sum, (v.map ops).sum + v.card⟩

theorem sum_val [Fintype X] (f : X → Work) :
    (sum f).val = ∑ x, (f x).val := by
  simp only [sum,Multiset.map_map]
  rfl

theorem sum_ops [Fintype X] (f : X → Work) :
    (sum f).ops = ∑ x, (f x).ops + Fintype.card X := by
  simp only [sum,Multiset.map_map,Multiset.card_map]
  rfl

theorem sum_ops_le [Fintype X] {f : X → Work} {c : ℕ} (h : ∀ x, (f x).ops ≤ c) :
    (sum f).ops ≤ Fintype.card X * (c+1) := by
  rw [sum_ops,Nat.mul_succ]
  exact Nat.add_le_add_right ((sum_le_card_nsmul _ _ c (fun x _ => h x)).trans_eq
    (by rw [card_univ,smul_eq_mul])) _

end Work

structure Table (X : Type) where
  cells : Multiset (X × Work)
  ops : ℕ

namespace Table

def empty : Table X := ⟨0,0⟩

def write [Fintype X] (base : ℕ) (f : X → Work) : Table X :=
  let rows := (univ : Finset X).val.map fun x => (x,f x)
  ⟨rows,base + (rows.map fun p => p.2.ops).sum + rows.card⟩

def read [DecidableEq X] (D : Table X) (x : X) : Work :=
  ⟨(D.cells.map fun p => if p.1 = x then p.2.val else 0).sum, 2 * D.cells.card⟩

theorem read_empty [DecidableEq X] (x : X) : (empty.read x).val = 0 := by
  simp [empty,read]

theorem read_write [DecidableEq X] [Fintype X] (base : ℕ) (f : X → Work) (x : X) :
    ((write base f).read x).val = (f x).val := by
  simp only [read,write,Multiset.map_map,Function.comp_apply]
  change (∑ i, if i = x then (f i).val else 0) = _
  simp

theorem write_ops [Fintype X] (base : ℕ) (f : X → Work) :
    (write base f).ops = base + (Work.sum f).ops := by
  simp only [write,Work.sum,Multiset.map_map,Multiset.card_map,Nat.add_assoc]
  rfl

end Table

variable (G : System S T) (A : Automaton T Q)
    [Fintype Q] [DecidableEq S] [DecidableEq Q]

def term (D : Table (S × Q)) (q : Q) (t : T) : Work :=
  match G.kids t with
  | .leaf => ⟨A.leaf t q,1⟩
  | .unary i => Work.sum fun a : Q =>
      Work.times ⟨A.unary t q a,1⟩ (D.read (i,a))
  | .split i j => Work.sum fun a : Q => Work.sum fun b : Q =>
      Work.times (Work.times ⟨A.split t q a b,1⟩ (D.read (i,a))) (D.read (j,b))

variable [Fintype T]

def cell (D : Table (S × Q)) (p : S × Q) : Work :=
  Work.sum fun t =>
    if G.src t = p.1 then
      let v := term G A D p.2 t
      ⟨v.val,v.ops + 1⟩
    else ⟨0,1⟩

variable [Fintype S]

/-- At each round, all entries of the preceding round are shared. -/
def table : ℕ → Table (S × Q)
  | 0 => Table.empty
  | d+1 =>
    let D := table d
    Table.write D.ops (cell G A D)

variable [DecidablePred G.root]

def roots (D : Table (S × Q)) : Work :=
  Work.sum fun s =>
    if G.root s then
      let w := Work.sum fun q => Work.times ⟨A.final q,1⟩ (D.read (s,q))
      ⟨w.val,w.ops+1⟩
    else ⟨0,1⟩

def compute (d : ℕ) : Work :=
  let D := table G A d
  let v := roots G A D
  ⟨v.val,D.ops + v.ops⟩

variable (B : Automaton T R) [Fintype R] [DecidableEq R]

/-- An exact Gram entry and the number of arithmetic operations and
tests, before accounting for bit complexity. -/
def entry : Work := compute G (A.tensor B) (Fintype.card S)

end IntervalSums.Flow.TreeGram
