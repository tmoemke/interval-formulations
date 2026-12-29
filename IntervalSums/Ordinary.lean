/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CheckedReduction
public import IntervalSums.FlowLift
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ordinary transitions of the rank tree

A state uses the two **inclusive** physical cuts, the height, the automaton
states there, and two truncated distances. The exclusive upper cut in
`Marks.Tree` is therefore one more than `hi`. The rank origin is absent.
A leaf with several physical cuts consumes one zero arc at a time. This
refinement adds no choices exponential in the physical length.
-/
namespace IntervalSums.Ordinary
open Truncation
noncomputable section
open Classical

variable {n H D : ℕ} {A S I Z : Type}

def alphabet (D H : ℕ) := (Finset.range (2^(H+1))).image (tau D)
abbrev Gap (D H : ℕ) := ↥(alphabet D H)

structure State (n H D : ℕ) (S : Type) where
  level : Fin (H+2)
  lo : Fin (n+1)
  hi : Fin (n+1)
  first : S
  last : S
  left : Gap D H
  right : Gap D H


def State.boundary (s : State n H D S) : ℕ × ℕ := (s.left.val,s.right.val)

def State.order (s : State n H D S) := s.level.val * (n+1) + (s.hi.val - s.lo.val)

inductive Move (n : ℕ) (A : Type)
  | stop
  | left
  | right
  | take (i : Fin n) (a : A)
  deriving Fintype

variable (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)

/-- The only tests on rank information are the two local boundary
updates and the gap check at a genuine split. -/
inductive Rule (s : State n H D S) : Move n A → Flow.Branch (State n H D S) → Prop where
  | stop (h : s.level.val = 0) (eq : s.lo = s.hi) (same : s.first = s.last)
      (g : s.boundary = (0,0)) : Rule s .stop .leaf
  | step (i : Fin n) (a : A) (v : State n H D S)
      (h : s.level.val = 0) (low : s.lo = i.castSucc) (inside : i.val < s.hi.val)
      (g : s.boundary = (0,0))
      (hv : v.level.val = 0) (l : v.lo = i.succ) (u : v.hi = s.hi) (r : v.last = s.last)
      (arc : P.transition i s.first a v.first) (zero : X i a = 0) :
      Rule s (.take i a) (.unary v)
  | left (v : State n H D S) (h : s.level.val = v.level.val + 1)
      (l : v.lo = s.lo) (u : v.hi = s.hi) (f : v.first = s.first) (r : v.last = s.last)
      (g : s.boundary = (v.left.val, tau D (2^v.level.val + v.right.val))) :
      Rule s .left (.unary v)
  | right (v : State n H D S) (h : s.level.val = v.level.val + 1)
      (l : v.lo = s.lo) (u : v.hi = s.hi) (f : v.first = s.first) (r : v.last = s.last)
      (g : s.boundary = (tau D (2^v.level.val + v.left.val), v.right.val)) :
      Rule s .right (.unary v)
  | split (i : Fin n) (a : A) (v u : State n H D S)
      (h : s.level.val = v.level.val + 1) (hu : u.level.val = v.level.val)
      (l : v.lo = s.lo) (r : u.hi = s.hi) (j : v.hi = i.castSucc) (j' : u.lo = i.succ)
      (f : v.first = s.first) (b : u.last = s.last)
      (arc : P.transition i v.last a u.first)
      (check : passes δ v.right.val u.left.val (X i a))
      (g : s.boundary = (v.left.val,u.right.val)) :
      Rule s (.take i a) (.split v u)

abbrev Tuple (H D : ℕ) :=
  {x : State n H D S × Move n A × Flow.Branch (State n H D S) // Rule P X δ x.1 x.2.1 x.2.2}

variable {P X δ}

abbrev src (t : Tuple P X δ H D) := t.1.1
abbrev move (t : Tuple P X δ H D) := t.1.2.1
abbrev kids (t : Tuple P X δ H D) := t.1.2.2

theorem State.order_lt {s v : State n H D S} (h : s.level.val = v.level.val + 1) :
    v.order < s.order := by
  rw [State.order,State.order,h,Nat.succ_mul]
  omega

theorem down (t : Tuple P X δ H D) (s : State n H D S)
    (hs : (kids t).Has s) : s.order < (src t).order := by
  obtain ⟨⟨a,m,k⟩,ht⟩ := t
  change k.Has s at hs
  change s.order < a.order
  dsimp only at ht
  cases ht with
  | stop => exact hs.elim
  | step i x v h low inside g hv l u =>
    change v = s at hs
    subst s
    rw [State.order,State.order,h,hv,l,u,low]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  | left v h | right v h =>
    change v = s at hs
    subst s
    exact State.order_lt h
  | split i x v u h hu =>
    change v = s ∨ u = s at hs
    rcases hs with rfl|rfl
    · exact State.order_lt h
    · exact State.order_lt (by omega)

variable (P X δ) (H D : ℕ)

def grammar : Flow.System (State n H D S) (Tuple P X δ H D) where
  src := src
  kids := kids
  root s := s.level.val = H+1 ∧ s.lo = 0 ∧ s.hi = Fin.last n ∧
    P.initial s.first ∧ P.final s.last
  height := State.order
  down := down

variable {P X δ H D}

def emit (f : Fin n → A → ℝ) (t : Tuple P X δ H D) : ℝ :=
  match move t with
  | .take i a => f i a
  | _ => 0

def erase : Flow.Tree (Tuple P X δ H D) → Marks.Tree
  | .leaf _ => .leaf
  | .unary t y =>
    match move t with
    | .left => .node ((src t).hi.val+1) (erase y) .gap
    | .right => .node (src t).lo.val .gap (erase y)
    | _ => .leaf
  | .split t y z =>
    match move t with
    | .take i _ => .node (i.val+1) (erase y) (erase z)
    | _ => .gap

def steps (X : Fin n → A → ℕ) (x : Word n A) (i : ℕ) :=
  if hi : i < n then X ⟨i,hi⟩ (x ⟨i,hi⟩) else 0

@[simp] theorem steps_at (i : Fin n) (x : Word n A) : steps X x i.val = X i (x i) := by
  rw [steps,dif_pos i.isLt]

section Sizes

abbrev Payload (n H D : ℕ) (S : Type) :=
  Fin (H+2) × Fin (n+1) × Fin (n+1) × S × S × Gap D H × Gap D H

def State.code (s : State n H D S) : Payload n H D S :=
  (s.level,s.lo,s.hi,s.first,s.last,s.left,s.right)

theorem State.code_inj : Function.Injective (State.code (n := n) (H := H) (D := D) (S := S)) := by
  rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩
  simp [State.code]

def branchCode {Y : Type} : Flow.Branch Y → Option (Y × Option Y)
  | .leaf => none
  | .unary u => some (u,none)
  | .split u v => some (u,some v)

theorem branchCode_inj {Y : Type} : Function.Injective (branchCode (Y := Y)) := by
  intro u v
  cases u <;> cases v <;> simp [branchCode]

def Move.code : Move n A → Option (Fin n × A) ⊕ Bool
  | .stop => .inl none
  | .left => .inr false
  | .right => .inr true
  | .take i a => .inl (some (i,a))

theorem Move.code_inj : Function.Injective (Move.code (n := n) (A := A)) := by
  intro u v
  cases u <;> cases v <;> simp [Move.code]

def tupleCode (t : Tuple P X δ H D) :=
  (src t, (move t).code, branchCode (kids t))

theorem tupleCode_inj :
    Function.Injective (tupleCode (P := P) (X := X) (δ := δ) (H := H) (D := D)) := by
  rintro ⟨⟨s,m,k⟩,h⟩ ⟨⟨s',m',k'⟩,h'⟩ he
  simp only [tupleCode,src,move,kids,Prod.mk.injEq, Move.code_inj.eq_iff,
    branchCode_inj.eq_iff] at he
  exact Subtype.ext (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))

variable [Fintype S]

instance : Fintype (State n H D S) := Fintype.ofInjective _ State.code_inj

def stateBound (n H D s : ℕ) := (H+2) * (n+1)^2 * s^2 * ((H+2)*2^D)^2

theorem states (hD : 0 < D) :
    Fintype.card (State n H D S) ≤ stateBound n H D (Fintype.card S) := by
  apply (Fintype.card_le_of_injective _ State.code_inj).trans
  simp only [Payload, Gap, Fintype.card_prod, Fintype.card_fin,Fintype.card_coe]
  have hk : (alphabet D H).card ≤ (H+2) * 2^D := tau_card hD H
  unfold stateBound
  apply le_trans (b := (H+2)*((n+1)*((n+1)*(Fintype.card S*(Fintype.card S*(((H+2)*2^D)*((H+2)*2^D)))))))
  · gcongr
  exact le_of_eq (by ring)

variable [Fintype A]

instance : Fintype (Tuple P X δ H D) := Fintype.ofInjective _ tupleCode_inj

def tupleBound (n H D s a : ℕ) :=
  let b := stateBound n H D s
  b * (n*a + 3) * (b*(b+1)+1)

theorem tuples (hD : 0 < D) :
    Fintype.card (Tuple P X δ H D) ≤ tupleBound n H D (Fintype.card S) (Fintype.card A) := by
  apply (Fintype.card_le_of_injective _ tupleCode_inj).trans
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin, tupleBound, mul_assoc]
  have h := states (n := n) (H := H) (S := S) hD
  gcongr

end Sizes
end
end IntervalSums.Ordinary
