/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateCompact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Filtering the executable candidate list

A decision procedure for the local rules suffices to obtain a complete
duplicate-free transition list. Its cost per call is separate from the
cost of generating and filtering the candidates.
-/
namespace IntervalSums.Enumerate
open Enumeration Protocol Ordinary

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

variable {n H D m R : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}

def legal (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (W : Decorated.Rules (Tag n m)) (p : Candidate n H D m S A) : Prop :=
  Rule P X δ p.1.1 p.1.2.1 p.1.2.2 ∧ Decorated.Extra W p.1.1 p.1.2.1 p.1.2.2
    p.2.1 p.2.2.1 p.2.2.2

def eraseTuple (t : Decorated.Tuple P X δ H D W) : Candidate n H D m S A :=
  (t.val.1.val,t.val.2)

variable (judge : DecidablePred (legal (H:=H) (D:=D) P X δ W))

def toTuple (p : Candidate n H D m S A) : Option (Decorated.Tuple P X δ H D W) :=
  @dite _ (legal P X δ W p) (judge p)
    (fun h => some ⟨(⟨p.1,h.1⟩,p.2),h.2⟩) (fun _ => none)

theorem toTuple_iff (p : Candidate n H D m S A) (t : Decorated.Tuple P X δ H D W) :
    toTuple judge p = some t ↔ p = eraseTuple t := by
  constructor
  · intro h
    unfold toTuple at h
    split at h
    · exact congrArg eraseTuple (Option.some.inj h)
    contradiction
  rintro rfl
  have ht : legal P X δ W (eraseTuple t) := ⟨t.val.1.property,t.property⟩
  unfold toTuple
  exact dif_pos ht

def tuples (hD : 0 < D) (s : Input S) (a : Input A) :
    Enumeration (Decorated.Tuple P X δ H D W) :=
  (candidates n H m hD s a).filterMap (toTuple judge)
    (fun p q t hp hq => ((toTuple_iff judge p t).mp hp).trans ((toTuple_iff judge q t).mp hq).symm)
    (fun t => ⟨eraseTuple t,(toTuple_iff judge _ _).mpr rfl⟩)

theorem tuples_visits (hD : 0 < D) (s : Input S) (a : Input A) :
    (tuples judge hD s a).visits =
      (candidates n H m hD s a).visits + (candidates n H m hD s a).entries.length := rfl

theorem tuples_bound (hD : 0 < D) (s : Input S) (a : Input A)
    (p : Parameters n H D m R) (hs : s.data.length ≤ R) (ha : a.data.length ≤ R) :
    (tuples judge hD s a).Fits R 3209 := by
  unfold tuples
  apply Fits.filterMap
  exact p.candidates_fit hD hs ha

end IntervalSums.Enumerate
