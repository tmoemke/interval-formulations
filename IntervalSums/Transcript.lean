/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Attaching an adaptive transcript to the ordinary grammar

A tuple has three ports. Each port can retain a different set of answers
and use its own numbering on the shared edge. The test on the numbering
is an equality of fibres. A fixed edge transcript specifies precisely
the answers to the retained slots, with all completions allowed.
-/
namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Table
variable {C D E : Type} [DecidableEq D] [DecidableEq E] {W : Table C}
    {f : D → C} {g : E → C} {s : Finset D} {c : C}

/-- Transport the leaves of a legal read along an injection. -/
theorem Read.rename (h : W.Read f c s) (p : D → E) (hi : Function.Injective p)
    (he : ∀ i, g (p i) = f i) : W.Read g c (s.image p) := by
  induction h with
  | done i =>
    rw [image_singleton,← he i]
    exact .done _
  | impossible hz =>
    rw [image_empty]
    exact .impossible hz
  | @ask _ A _ _ parts hl hd _ ih =>
    rw [biUnion_image]
    refine .ask hl ?_ ih
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨i,hi₁,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,hij⟩ := mem_image.mp hv
    exact disjoint_left.mp (hd ha hb hab) hi₁ (hi hij ▸ hj)

end Table

namespace Transcript
open System
variable {S T D A B : Type} (G : System S T)

/-- A tuple can retain any view of its answers at each port. -/
abbrev Views (T D A B : Type) := T → Port → (D → A) → B
variable (v : Views T D A B)

def children (t : T) (x : D → A) : Branch (S × B) :=
  match G.kids t with
  | .leaf => .leaf
  | .unary u => .unary (u,v t .left x)
  | .split u w => .split (u,v t .left x) (w,v t .right x)

def expand : System (S × B) (T × (D → A)) where
  src z := (G.src z.1,v z.1 .source z.2)
  kids z := children G v z.1 z.2
  root s := G.root s.1
  height s := G.height s.1
  down := by
    rintro ⟨t,x⟩ ⟨s,b⟩ h
    apply G.down t s
    dsimp only [children] at h
    cases he : G.kids t <;> simp [he,Branch.Has] at h ⊢
    · exact h.1
    · exact h.imp And.left And.left

def forget : Projection (expand G v) G where
  tuple := Prod.fst
  state := Prod.fst
  src _ := rfl
  kids := by
    rintro ⟨t,x⟩
    change G.kids t = (children G v t x).map Prod.fst
    cases he : G.kids t <;> simp [children,he,Branch.map]
  root _ h := h

theorem port (t : T) (x : D → A) (i : Port) :
    (expand G v).port (t,x) i = (G.port t i).map (fun s => (s,v t i x)) := by
  cases i <;> cases he : G.kids t <;> simp [System.port,expand,children,he]

open Comparison.Adaptive

variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

/-- Masked answers satisfy the fibre condition. -/
def masked (keep : T → Port → Finset D) : Views T D A (D → Option A) :=
  fun t i x j => if j ∈ keep t i then some (x j) else none

def Identifies (keep : T → Port → Finset D) :=
  ∀ t i x y, v t i y = v t i x ↔ ∀ j ∈ keep t i, y j = x j

omit [Fintype D] [Fintype A] [DecidableEq A] in
theorem masked_identifies (keep : T → Port → Finset D) :
    Identifies (masked (A := A) keep) keep := by
  intro t i x y
  constructor
  · intro h j hj
    simpa [masked,hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : j ∈ keep t i
    · simp [masked,hj,h j hj]
    · simp [masked,hj]

variable [Fintype T] [DecidableEq T] [DecidableEq S] [DecidableEq B]

theorem fibre {keep : T → Port → Finset D} (hid : Identifies v keep)
    (t : T) (i : Port) (x : D → A) (s : S) (hs : G.port t i = some s) :
    ((univ.filter fun u => (expand G v).port u i = some (s,v t i x)).filter
      fun u => (forget G v).tuple u = t) =
       (completions (keep t i) x).image (fun y => (t,y)) := by
  ext ⟨u,y⟩
  by_cases hu : u = t
  · subst u
    simp [forget,port,hs,hid t i x y,mem_completions]
  · simp [forget,hu,Ne.symm hu]

end Transcript
end
end IntervalSums.Flow
