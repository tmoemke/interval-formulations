/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTreeEntry
public import IntervalSums.MachineLookupPT
public import IntervalSums.EnumerateSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a production and its child values

A missing child is encoded with its presence bit cleared and a copy
of the source name as a dummy address. Thus both address lookups are
valid even at a leaf. The presence bits select the correct arithmetic.
-/
namespace IntervalSums.Machine.TreeDP
open Flow
open Enumerate (Input)

variable {S T : Type}
def left (s : S) : Branch S → S
  | .split a _ => a
  | _ => s

def right (s : S) : Branch S → S
  | .split _ b => b
  | .unary a => a
  | .leaf => s

def binary : Branch S → Bool
  | .split .. => true
  | _ => false

def nonempty : Branch S → Bool
  | .leaf => false
  | _ => true

structure Data (S T : Type) where
  G : System S T
  eq : DecidableEq S
  root : DecidablePred G.root
  price : T → Rat
  message : T → Tape
  key : S → Tape
  inj : Function.Injective key
  states : Input S
  rules : List T
  complete : ∀ t, t ∈ rules

namespace Data
variable (d : Data S T)

def height (t : T) := d.G.height (d.G.src t)
def accepts (t : T) := @decide (d.G.root (d.G.src t)) (d.root _)
def deps (t : T) :=
  let b := d.G.kids t
  let s := d.G.src t
  Frame.encode [binary b] (Frame.encode [nonempty b]
    (Frame.encode (d.key (left s b)) (d.key (right s b))))
def payload (t : T) :=
  Frame.encode (d.key (d.G.src t)) (Frame.encode [d.accepts t]
    (Frame.encode (ratField (d.price t)) (Frame.encode (d.message t) (d.deps t))))
def rule := Height.encode d.height d.payload
def rows (f : S → System.Entry T Rat) :=
  assoc d.key (fun a => encode (view d.message (f a))) d.states.data

def branch (t : T) (f : S → System.Entry T Rat) :=
  let r := d.price t
  let z := d.message t
  let b := d.G.kids t
  let u := view d.message (f (left (d.G.src t) b))
  let v := view d.message (f (right (d.G.src t) b))
  if binary b then two r z u v
  else if nonempty b then one r z v else leaf r z

theorem branch_eq (t : T) (f : S → System.Entry T Rat) :
    d.branch t f = view d.message (d.G.offer d.price f t) := by
  simp only [branch,System.offer]
  cases d.G.kids t with
  | leaf => rfl
  | unary a => simp only [binary,nonempty,right,Bool.false_eq_true,if_false,if_true]; rcases f a with _|⟨x,r⟩ <;> rfl
  | split a b =>
    simp only [binary,left,right,if_true]
    rcases f a with _|⟨x,r⟩ <;> rcases f b with _|⟨y,s⟩ <;> rfl

end Data

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {U V : ι → Type}
    {d : (i : ι) → Data (U i) (V i)} {t : (i : ι) → V i}
    {f : (i : ι) → U i → System.Entry (V i) Rat}

theorem lookup_pt {a : (i : ι) → U i}
    (h : PT R x (fun i => (d i).rows (f i))) (g : PT R x (fun i => (d i).key (a i))) :
    PT R x (fun i => encode (view (d i).message (f i (a i)))) :=
  h.lookup g (fun i _ he => (d i).inj he)
    (fun i => (d i).states.nodup) (fun i => (d i).states.complete _)

theorem offer_pt (h : PT R x (fun i => (d i).rule (t i)))
    (g : PT R x (fun i => (d i).rows (f i))) :
    PT R x (fun i => encode (view (d i).message ((d i).G.offer (d i).price (f i) (t i)))) := by
  have v := h.right.right.right
  have b := v.right.right
  have l := lookup_pt g b.right.right.left
  have r := lookup_pt g b.right.right.right
  have hb := two_pt v.left v.right.left l r
  have hu := one_pt v.left v.right.left r
  have hl := present_pt v.left v.right.left
  exact (b.left.ite hb (b.right.left.ite hu hl)).eq
    (fun i => by rw [← Data.branch_eq]; simp only [Data.branch]; split_ifs <;> rfl)

end IntervalSums.Machine.TreeDP
