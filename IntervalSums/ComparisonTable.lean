/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonCode
public import IntervalSums.ComparisonRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A comparison is a legal adaptive table read

Each answer in a walk occupies a distinct slot. Earlier answers
determine the prefix length requested at the next slot. A complete
script recovers exactly the addresses and result of the oracle walk.
The mass of all scripts extending any time-closed prefix is the table
mass of that prefix.
-/

namespace IntervalSums.Comparison
open Finset Flow Adaptive
noncomputable section
open Classical

variable {p T d h : ℕ}

def time : Slot T → ℕ
  | .inl (i,_) => i.val
  | .inr _ => T

def scriptOracle (x : Slot T → Reply) : Oracle T
  | .inl (i,j,_) => x (.inl (i,j))
  | .inr _ => x (.inr ())

theorem script_at (f : Plan T) (x : Slot T → Reply) (u : Slot T) :
    scriptOracle x (addresses h f u) = x u := by
  rcases u with ⟨i,j⟩|⟨⟩ <;> rfl

theorem trace_past {f g : Plan T} (s : State) (i : Fin T) (he : ∀ j < i, f j = g j) :
    trace h f s i = trace h g s i := by
  induction T generalizing s with
  | zero => exact Fin.elim0 i
  | succ T ih =>
    cases i using Fin.cases with
    | zero => simp [trace]
    | succ i =>
      rw [trace,trace,Fin.cons_succ,Fin.cons_succ,he 0 (Fin.succ_pos i)]
      exact ih _ _ (fun j hj => he _ (Fin.succ_lt_succ_iff.mpr hj))

variable (h : ℕ) (t : Tape p T) (a : Number d)

def script (x : Slot T → Reply) := addresses h (plan t a (scriptOracle x))

theorem script_correct (r : Oracle T) :
    let x := fun u => r (addresses h (plan t a r) u)
    run h t a (scriptOracle x) = run h t a r ∧ script h t a x = addresses h (plan t a r) :=
  only_reads h t a r _ (fun u => script_at _ _ u)

theorem script_causal : Causal time (script h t a) := by
  intro u x y he
  have hp (i : Fin T) (hi : i.val < time u) :
      plan t a (scriptOracle x) i = plan t a (scriptOracle y) i := by
    funext c
    have hc (j) : x (.inl (i,j)) = y (.inl (i,j)) := he _ hi
    simp [plan,check,scriptOracle,hc]
  rcases u with ⟨i,j⟩|⟨⟩
  · have eq := trace_past (h := h) (f := plan t a (scriptOracle x))
      (g := plan t a (scriptOracle y)) [] i (fun j hj => hp j hj)
    simp [script,addresses,eq]
  have eq : plan t a (scriptOracle x) = plan t a (scriptOracle y) :=
    funext fun i => hp i i.isLt
  rw [script,script,eq]

theorem script_mem (s : Finset (Slot T)) (x : Slot T → Reply) :
    record (script h t a) s x ∈ requests h T := by
  have he := encodes h (plan t a (scriptOracle x)) (fun u => if u ∈ s then some (x u) else none)
  convert he using 1
  funext u
  by_cases hu : u ∈ s <;> simp [hu,record,script]

variable {C : Type} (W : Table C) (entry : Record (Slot T) (Probe T) Reply → C)
    (hw : Allows W entry (requests h T))

include hw in
theorem script_read {s : Finset (Slot T)} (hs : Closed time s) (x : Slot T → Reply) :
    W.Read (fun y => entry (record (script h t a) univ y))
      (entry (record (script h t a) s x)) (completions s x) :=
  Adaptive.read W entry _ hw (script_causal h t a) (script_mem h t a) hs x

include hw in
theorem script_marginal {s : Finset (Slot T)} (hs : Closed time s) (x : Slot T → Reply) :
    (∑ y ∈ completions s x, W.mass (entry (record (script h t a) univ y))) =
      W.mass (entry (record (script h t a) s x)) :=
  (script_read h t a W entry hw hs x).total

include hw in
theorem script_total :
    (∑ y, W.mass (entry (record (script h t a) univ y))) = W.mass (entry (fun _ => none)) := by
  have he := script_marginal h t a W entry hw (s := ∅) (by simp [Closed]) (fun _ => 0)
  simpa [completions,record] using! he

end
end IntervalSums.Comparison
