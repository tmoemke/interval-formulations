/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedSelect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Witnesses carried by a rule in the service recursion

A local action emits one name for every exact coordinate that it sets.
In particular a served request contributes its identifier, and an arc
contributes the pair consisting of its layer and its identifier.
-/
namespace IntervalSums.ServiceDP
open MixedService MixedPivot CutCommonWord Service
noncomputable section

variable {V G I S : Type} {n B : ℕ} {X : Input V G I n}

def arc (X : Input V G I n) (e : Letter G n B) : List (Exact G I n) :=
  .inl (.inl (e.1,e.2.1)) :: (if X.opening e.2.1 then [.inl (.inr e.1)] else [])

def marks (X : Input V G I n) (ps : List (S ⊕ Letter G n B)) :=
  ps.flatMap (Sum.elim (fun _ => []) (arc X))

variable [Fintype I]

def served : Act X B → List (Exact G I n)
  | .inr (.inl ⟨p,k,y⟩) => if y then [.inr (p.offers.get k)] else []
  | _ => []

def outputs (t : Act X B) := served t ++ marks X (parts t)

def weight {D : Type} (d : D) (l : List D) : ℝ := by
  classical
  exact (l.map (fun v => if v = d then (1:ℝ) else 0)).sum

theorem weight_append {D : Type} (d : D) (l r : List D) :
    weight d (l ++ r) = weight d l + weight d r := by simp [weight]

omit [Fintype I] in
theorem marks_served (ps : List (S ⊕ Letter G n B)) (i : I) :
    weight (.inr i) (marks X ps) = 0 := by
  induction ps with
  | nil => simp [marks,weight]
  | cons p ps ih =>
    rw [marks,List.flatMap_cons,weight_append]
    change _ + weight _ (marks X ps) = _
    rw [ih,add_zero]
    cases p with
    | inl s => simp [weight]
    | inr e => cases he : X.opening e.2.1 <;> simp [weight,arc,he]

omit [Fintype I] in
theorem arc_coord (e : Letter G n B) (c : PathCoord G n) :
    weight (.inl c) (arc X e) = X.readArc c e := by
  rcases c with ⟨j,g⟩|j
  · by_cases hj : e.1 = j <;> by_cases hg : e.2.1 = g <;>
      cases he : X.opening e.2.1 <;> simp only [arc,he] <;> simp [weight,Input.readArc,hj,hg]
  · by_cases hj : e.1 = j <;> cases he : X.opening e.2.1 <;>
      simp [weight,arc,Input.readArc,he,hj,bit]

omit [Fintype I] in
theorem marks_coord (ps : List (S ⊕ Letter G n B)) (c : PathCoord G n) :
    weight (.inl c) (marks X ps) = fees (X.readArc c) ps := by
  induction ps with
  | nil => simp [marks,fees,weight]
  | cons p ps ih =>
    rw [marks,List.flatMap_cons,weight_append]
    change _ + weight _ (marks X ps) = _
    rw [ih]
    cases p with
    | inl s => simp [fees,weight]
    | inr e => simp [arc_coord,fees]

theorem outputs_coord (t : Act X B) (c : PathCoord G n) :
    weight (.inl c) (outputs t) = fees (X.readArc c) (parts t) := by
  rw [outputs,weight_append,marks_coord]
  suffices hh : weight (.inl c) (served t) = 0 by simp [hh]
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · simp [served,weight]
  · cases y <;> simp [weight,served]
  · simp [served,weight]

variable [DecidableEq I]

theorem outputs_served (t : Act X B) (i : I) :
    weight (.inr i) (outputs t) = given i t := by
  rw [outputs,weight_append,marks_served,add_zero]
  rcases t with ⟨p,e⟩|⟨p,k,y⟩|p
  · simp [weight,served,given,bit,ticket]
  · cases y <;> simp [weight,served,given,bit,ticket]
  · simp [weight,served,given,bit,ticket]

end
end IntervalSums.ServiceDP
