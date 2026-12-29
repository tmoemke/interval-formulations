/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSortPT
public import IntervalSums.FlowSolveCorrect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed maximization with a variable-length witness

A successful record carries the exact rational objective and a word
of emitted data in preorder. A failed record has its own flag. In a
tie, keep the entry on the left, exactly as in System.better.
-/
namespace IntervalSums.Machine.TreeDP
open Flow
abbrev Cell := Option (Rat × Tape)

def score (v : Cell) := (v.getD (0,[])).1
def word (v : Cell) := (v.getD (0,[])).2
def encode (v : Cell) :=
  Frame.encode [v.isSome] (Frame.encode (ratField (score v)) (word v))

def best (a b : Cell) : Cell :=
  if a.isSome then
    if b.isSome then if score b ≤ score a then a else b else a
  else b

def leaf (r : Rat) (z : Tape) : Cell := some (r,z)
def one (r : Rat) (z : Tape) (a : Cell) : Cell :=
  if a.isSome then some (r + score a, z ++ word a) else none
def two (r : Rat) (z : Tape) (a b : Cell) : Cell :=
  if a.isSome then
    if b.isSome then some (r + (score a + score b), z ++ (word a ++ word b)) else none
  else none

def emit {T : Type} (f : T → Tape) : Flow.Tree T → Tape
  | .leaf t => f t
  | .unary t x => f t ++ emit f x
  | .split t x y => f t ++ (emit f x ++ emit f y)

def view {T : Type} (f : T → Tape) (v : System.Entry T Rat) : Cell :=
  v.map (fun p => (p.2,emit f p.1))

theorem view_better {T : Type} (f : T → Tape) (a b : System.Entry T Rat) :
    view f (System.better a b) = best (view f a) (view f b) := by
  rcases a with _|⟨a,r⟩ <;> rcases b with _|⟨b,s⟩ <;>
    simp [view,System.better,best,score]
  split <;> rfl

variable {ι : Type} {R : ι → Nat} {x z : ι → Tape} {v u : ι → Cell} {r : ι → Rat}

theorem best_pt (h : PT R x (fun i => encode (v i))) (g : PT R x (fun i => encode (u i))) :
    PT R x (fun i => encode (best (v i) (u i))) := by
  have b := g.right.left.leRat h.right.left
  exact (h.left.ite (g.left.ite (b.ite h g) h) g).eq (fun i => by
    simp only [best,decide_eq_true_eq]
    split_ifs <;> rfl)

theorem present_pt (h : PT R x (fun i => ratField (r i))) (g : PT R x z) :
    PT R x (fun i => encode (some (r i,z i))) :=
  (PT.const h.input [true]).pair (h.pair g)

theorem one_pt (h : PT R x (fun i => ratField (r i))) (g : PT R x z)
    (a : PT R x (fun i => encode (v i))) :
    PT R x (fun i => encode (one (r i) (z i) (v i))) := by
  have p := present_pt (h.addRat a.right.left) (g.append a.right.right)
  exact (a.left.ite p (PT.const a.input (encode none))).eq
    (fun i => by simp only [one]; split <;> rfl)

theorem two_pt (h : PT R x (fun i => ratField (r i))) (g : PT R x z)
    (a : PT R x (fun i => encode (v i))) (b : PT R x (fun i => encode (u i))) :
    PT R x (fun i => encode (two (r i) (z i) (v i) (u i))) := by
  have p := present_pt (h.addRat (a.right.left.addRat b.right.left))
    (g.append (a.right.right.append b.right.right))
  have no := PT.const a.input (encode none)
  exact (a.left.ite (b.left.ite p no) no).eq (fun i => by
    simp only [two]; split_ifs <;> rfl)

end IntervalSums.Machine.TreeDP
