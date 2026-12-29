/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSolveOrdinary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local annotations on ordinary rank trees

A label is present exactly on a nonempty interval of physical cuts.
The second component of a decorated state is absent while finishing
the path of zero contributions inside a previously priced leaf.
-/

namespace IntervalSums.Decorated
variable {B : Type}

structure Rules (B : Type) where
  root : B → Prop
  leaf : ℕ → ℕ → B → Prop
  node : ℕ → ℕ → ℕ → ℕ → B → Option B → Option B → Prop
  price : ℕ → ℕ → ℕ → B → ℝ

namespace Rules
variable (W : Rules B)

/-- Indices after the rank tree are height, lower and exclusive upper
physical cuts, optional label, and sum of all prices. -/
inductive Annotated : Marks.Tree → ℕ → ℕ → ℕ → Option B → ℝ → Prop
  | gap {e l : ℕ} : Annotated .gap e l l none 0
  | leaf {l u : ℕ} {b : B} (lt : l < u) (ok : W.leaf l u b) :
      Annotated .leaf 0 l u (some b) (W.price 0 l u b)
  | node {L R : Marks.Tree} {e l s u : ℕ} {b : B} {p q : Option B} {a d : ℝ}
      (lt : l < u) (ok : W.node (e+1) l s u b p q)
      (left : Annotated L e l s p a) (right : Annotated R e s u q d) :
      Annotated (.node s L R) (e+1) l u (some b) (W.price (e+1) l u b + (a+d))

def Accepts (T : Marks.Tree) (n H : ℕ) (a : ℝ) : Prop :=
  ∃ b, W.root b ∧ W.Annotated T (H+1) 0 (n+1) (some b) a

end Rules

noncomputable section
open Classical
variable {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

abbrev State (n H D : ℕ) (S B : Type) := Ordinary.State n H D S × Option B

/-- At height zero an absent label denotes a continuation. A present
label is tested once, on the full physical interval of the leaf. -/
def Rules.entry (W : Rules B) (s : Ordinary.State n H D S) : Option B → Prop
  | none => True
  | some b => W.leaf s.lo.val (s.hi.val+1) b

def Rules.charge (W : Rules B) (s : Ordinary.State n H D S) : Option B → ℝ
  | none => 0
  | some b => W.price s.level.val s.lo.val (s.hi.val+1) b

/-- The optional fields are the incoming label and then the labels
of the children in ordinary transition order. A unary transition
uses the first child field irrespective of the side of the gap. -/
inductive Extra (W : Rules B) (s : Ordinary.State n H D S) :
    Ordinary.Move n A → Flow.Branch (Ordinary.State n H D S) →
      Option B → Option B → Option B → Prop
  | stop {b : Option B} (ok : W.entry s b) : Extra W s .stop .leaf b none none
  | step {i : Fin n} {a : A} {v : Ordinary.State n H D S} {b : Option B}
      (ok : W.entry s b) : Extra W s (.take i a) (.unary v) b none none
  | left {v : Ordinary.State n H D S} {b p : B}
      (ok : W.node s.level.val s.lo.val (s.hi.val+1) (s.hi.val+1) b (some p) none) :
      Extra W s .left (.unary v) (some b) (some p) none
  | right {v : Ordinary.State n H D S} {b p : B}
      (ok : W.node s.level.val s.lo.val s.lo.val (s.hi.val+1) b none (some p)) :
      Extra W s .right (.unary v) (some b) (some p) none
  | split {i : Fin n} {a : A} {v u : Ordinary.State n H D S} {b p q : B}
      (ok : W.node s.level.val s.lo.val (i.val+1) (s.hi.val+1) b (some p) (some q)) :
      Extra W s (.take i a) (.split v u) (some b) (some p) (some q)

abbrev Tuple (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ) (H D : ℕ) (W : Rules B) :=
  {z : Ordinary.Tuple P X δ H D × Option B × Option B × Option B //
    Extra W (Ordinary.src z.1) (Ordinary.move z.1) (Ordinary.kids z.1) z.2.1 z.2.2.1 z.2.2.2}

abbrev base (t : Tuple P X δ H D W) := t.1.1
abbrev src (t : Tuple P X δ H D W) := (Ordinary.src (base t), t.1.2.1)

def pair {Y : Type} (p q : Option B) : Flow.Branch Y → Flow.Branch (Y × Option B)
  | .leaf => .leaf
  | .unary s => .unary (s,p)
  | .split s r => .split (s,p) (r,q)

abbrev kids (t : Tuple P X δ H D W) :=
  pair t.1.2.2.1 t.1.2.2.2 (Ordinary.kids (base t))

theorem down (t : Tuple P X δ H D W) (s : State n H D S B) (h : (kids t).Has s) :
    s.1.order < (src t).1.order := by
  apply Ordinary.down (base t)
  unfold kids at h
  cases he : Ordinary.kids (base t) <;> rw [he] at h
  · exact h.elim
  · exact congrArg Prod.fst h
  · rcases h with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

def grammar (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ) (H D : ℕ) (W : Rules B) :
    Flow.System (State n H D S B) (Tuple P X δ H D W) where
  src := src
  kids := kids
  root s := (Ordinary.grammar P X δ H D).root s.1 ∧ ∃ b, s.2 = some b ∧ W.root b
  height s := s.1.order
  down := down

def forget : Flow.Tree (Tuple P X δ H D W) → Flow.Tree (Ordinary.Tuple P X δ H D)
  | .leaf t => .leaf (base t)
  | .unary t x => .unary (base t) (forget x)
  | .split t x y => .split (base t) (forget x) (forget y)

def price (t : Tuple P X δ H D W) := W.charge (src t).1 (src t).2

def output (f : Fin n → A → ℝ) (t : Tuple P X δ H D W) :=
  Ordinary.emit f (base t) + price t

theorem total_output (z : Flow.Tree (Tuple P X δ H D W)) (f : Fin n → A → ℝ) :
    z.total (output f) = (forget z).total (Ordinary.emit f) + z.total price := by
  induction z <;> simp only [Flow.Tree.total,forget,output, *] <;> ring

theorem nodes_forget (z : Flow.Tree (Tuple P X δ H D W)) : (forget z).nodes = z.nodes := by
  induction z <;> simp only [Flow.Tree.nodes,forget, *]

private def unpair {Y : Type} : Flow.Branch (Y × Option B) → Flow.Branch Y
  | .leaf => .leaf
  | .unary s => .unary s.1
  | .split s r => .split s.1 r.1

private theorem unpair_pair (t : Tuple P X δ H D W) :
    Ordinary.kids (base t) = unpair ((grammar P X δ H D W).kids t) := by
  change Ordinary.kids (base t) = unpair (pair _ _ (Ordinary.kids (base t)))
  cases Ordinary.kids (base t) <;> rfl

theorem forget_valid {s : State n H D S B} {z : Flow.Tree (Tuple P X δ H D W)}
    (h : (grammar P X δ H D W).Valid s z) :
    (Ordinary.grammar P X δ H D).Valid s.1 (forget z) := by
  induction h with
  | leaf t he => exact .leaf (base t) ((unpair_pair t).trans (congrArg unpair he))
  | unary t he _ ih =>
    exact .unary (base t) ((unpair_pair t).trans (congrArg unpair he)) ih
  | split t he _ _ ih ih' =>
    exact .split (base t) ((unpair_pair t).trans (congrArg unpair he)) ih ih'

theorem forget_accepted {z : Flow.Tree (Tuple P X δ H D W)}
    (h : (grammar P X δ H D W).Accepted z) :
    (Ordinary.grammar P X δ H D).Accepted (forget z) := by
  have hv := forget_valid h.2
  rw [Flow.System.Accepted,hv.top]
  exact ⟨h.1.1,hv⟩

theorem nodes_le {z : Flow.Tree (Tuple P X δ H D W)}
    (h : (grammar P X δ H D W).Accepted z) : z.nodes ≤ (n+1)*(H+2) :=
  (nodes_forget z) ▸ Ordinary.nodes_le (forget_accepted h)

section Sizes
variable [Fintype B] [Fintype S] [Fintype A]

theorem state_bound (hD : 0 < D) :
    Fintype.card (State n H D S B) ≤
      Ordinary.stateBound n H D (Fintype.card S) * (Fintype.card B + 1) := by
  rw [Fintype.card_prod,Fintype.card_option]
  exact Nat.mul_le_mul_right _ (Ordinary.states hD)

theorem tuple_bound (hD : 0 < D) :
    Fintype.card (Tuple P X δ H D W) ≤
      Ordinary.tupleBound n H D (Fintype.card S) (Fintype.card A) * (Fintype.card B + 1)^3 := by
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  simp only [Fintype.card_prod,Fintype.card_option,pow_succ,pow_zero,one_mul,mul_assoc]
  exact Nat.mul_le_mul_right _ (Ordinary.tuples hD)

end Sizes
end
end IntervalSums.Decorated
