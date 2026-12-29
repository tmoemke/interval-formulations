/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateExtra
public import IntervalSums.GramProgram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating the turn grammar for the LP

Only the recent turns are stored. No physical rank or complete
packet is enumerated for this grammar.
-/
namespace IntervalSums.Enumerate.Turn
open Enumeration Ordinary

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D k m R : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Fin (2^k))}

abbrev Candidate (n H D k : ℕ) (S A : Type) :=
  (State n H D S × Move n A × Flow.Branch (State n H D S)) ×
    Option (Fin (2^k)) × Option (Fin (2^k)) × Option (Fin (2^k))

def sources (n H k : ℕ) (hD : 0 < D) (s : Input S) :
    Enumeration (Decorated.State n H D S (Fin (2^k))) :=
  (states n H hD s).prod (fins (2^k)).option

def candidates (n H k : ℕ) (hD : 0 < D) (s : Input S) (a : Input A) :
    Enumeration (Candidate n H D k S A) :=
  let v := states n H hD s
  let t := (fins (2^k)).option
  (v.prod ((actions n a).prod (branches v))).prod (t.prod (t.prod t))

def legal {k : ℕ} (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (W : Decorated.Rules (Fin (2^k))) (p : Candidate n H D k S A) : Prop :=
  Rule P X δ p.1.1 p.1.2.1 p.1.2.2 ∧ Decorated.Extra W p.1.1 p.1.2.1 p.1.2.2
    p.2.1 p.2.2.1 p.2.2.2

def eraseTuple (t : Decorated.Tuple P X δ H D W) : Candidate n H D k S A :=
  (t.val.1.val,t.val.2)

variable (judge : DecidablePred (legal (H:=H) (D:=D) P X δ W))

def toTuple (p : Candidate n H D k S A) : Option (Decorated.Tuple P X δ H D W) :=
  @dite _ (legal P X δ W p) (judge p)
    (fun h => some ⟨(⟨p.1,h.1⟩,p.2),h.2⟩) (fun _ => none)

theorem toTuple_iff (p : Candidate n H D k S A) (t : Decorated.Tuple P X δ H D W) :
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
  (candidates n H k hD s a).filterMap (toTuple judge)
    (fun p q t hp hq => ((toTuple_iff judge p t).mp hp).trans ((toTuple_iff judge q t).mp hq).symm)
    (fun t => ⟨eraseTuple t,(toTuple_iff judge _ _).mpr rfl⟩)

theorem tuples_visits (hD : 0 < D) (s : Input S) (a : Input A) :
    (tuples judge hD s a).visits =
      (candidates n H k hD s a).visits + (candidates n H k hD s a).entries.length := rfl

theorem sources_fit (hD : 0 < D) (s : Input S)
    (p : Parameters n H D m R) (hs : s.data.length ≤ R) (hk : 2^k ≤ R) :
    (sources n H k hD s).Fits R 30 :=
  (p.states_fit hD hs).prod (Fits.fins p.base (by rwa [pow_one] : 2^k ≤ R^1)).option

theorem tuples_fit (hD : 0 < D) (s : Input S) (a : Input A)
    (p : Parameters n H D m R) (hs : s.data.length ≤ R) (ha : a.data.length ≤ R)
    (hk : 2^k ≤ R) : (tuples judge hD s a).Fits R 104 := by
  have x := p.states_fit hD hs
  have t := (Fits.fins p.base (by rwa [pow_one] : 2^k ≤ R^1)).option
  have y : (branches (states n H hD s)).Fits R 58 := (x.prod x.option).option.map _ _
  unfold tuples
  apply Fits.filterMap
  exact (x.prod ((p.actions_fit ha).prod y)).prod (t.prod (t.prod t))

end IntervalSums.Enumerate.Turn

