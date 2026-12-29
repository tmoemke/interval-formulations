/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRounds
public import IntervalSums.GramLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational coordinates on the decorated grammar

From automata for the local records and the reported scores, assemble
the full list of coordinates including normalization, the two-sided
shift inequalities at each cut, and the letter projections. The latter
three families require at most two states per coordinate.
-/
namespace IntervalSums.Signed.Gram

open Decorated Finset Flow Flow.TreeGram Flow.TreeGram.Automaton

structure Test (T : Type) where
  State : Type
  finite : Fintype State
  eq : DecidableEq State
  read : Automaton T State

attribute [instance] Test.finite Test.eq

def test {T Q : Type} [Fintype Q] [DecidableEq Q] (a : Automaton T Q) : Test T :=
  ⟨Q,inferInstance,inferInstance,a⟩

namespace Grammar

variable {n H D K k : ℕ} {S A I Z C B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

abbrev Shifts (n H K : ℕ) := Fin (n+1) × Fin (H+2) × Bool × Fin K

abbrev Columns (C : Type) (n H K : ℕ) := C ⊕ Shifts n H K

abbrev Index (C A Z : Type) (n H K : ℕ) :=
  Fields (Columns C n H K) (axes n A Z)

theorem column_count [Fintype C] :
    Fintype.card (Columns C n H K) =
      Fintype.card C + (n+1) * ((H+2) * (2*K)) := by
  simp [Columns,Shifts]


variable (turn : B → Fin (2^k)) (M : C → Test (Decor P X δ H D W)) (Y : Z → Test (Decor P X δ H D W))

def tests [DecidableEq A] : Index C A Z n H K → Test (Decor P X δ H D W)
  | none => test (constant 1)
  | some (.inl (.inl c)) => M c
  | some (.inl (.inr j)) => test (shiftSlack turn j.1 j.2.1.val j.2.2)
  | some (.inr (.inl i)) => test (letter i)
  | some (.inr (.inr z)) => Y z

theorem states [DecidableEq A] {r : ℕ} (hr : 2 ≤ r)
    (hm : ∀ c, Fintype.card (M c).State ≤ r)
    (hy : ∀ z, Fintype.card (Y z).State ≤ r) (i : Index C A Z n H K) :
    Fintype.card (tests turn M Y i).State ≤ r := by
  rcases i with _|((c|j)|(i|z))
  · change Fintype.card Unit ≤ r
    simp
    omega
  · exact hm c
  · exact (show Fintype.card Bool ≤ r by simpa using hr)
  · exact (show Fintype.card Bool ≤ r by simpa using hr)
  · exact hy z

variable {Ω : Type} (x : Ω → Flow.Tree (Decor P X δ H D W))

def entries (ω : Ω) : Columns C n H K → ℝ
  | .inl c => (M c).read.value (x ω)
  | .inr j => shiftEntry x turn j.1 j.2.1.val ω j.2.2

def values [DecidableEq A] (ω : Ω) : axes n A Z → ℝ
  | .inl i => (letter i).value (x ω)
  | .inr z => (Y z).read.value (x ω)


theorem correct [DecidableEq A] (ω : Ω) (i : Index C A Z n H K) :
    ((tests turn M Y i).read.value (x ω) : ℝ) =
      pack 1 (entries turn M x ω) (values Y x ω) i := by
  rcases i with _|((_ | _)|(_ | _)) <;> try rfl
  change ((constant 1).value (x ω) : ℝ) = 1
  simp

theorem positive [Fintype Ω] (hw : TurnRead.Carries W turn) (hk : K ≤ k)
    (hx : ∀ ω, (Decorated.grammar P X δ H D W).Accepted (x ω))
    (p : Ω → ℝ) (hp : ∑ ω, p ω = 1) :
    Positive p (entries (K := K) turn M x) ↔
      Positive p (fun ω c => ((M c).read.value (x ω) : ℝ)) ∧
        ∀ (t : Fin (n+1)) (h : ℕ), h ≤ H+1 →
          ShiftInequalities p (fun ω => TurnRead.rank (x ω) t) H h K := by
  constructor
  · intro hm
    refine ⟨fun c => hm (.inl c),fun t h hh => ?_⟩
    exact (shift_positive x p turn t h hw hk hh hx hp).mp
      (fun j => hm (.inr (t,⟨h,Nat.lt_succ_of_le hh⟩,j)))
  rintro ⟨hm,hs⟩ (c|⟨t,h,j⟩)
  · exact hm c
  have hh : h.val ≤ H+1 := Nat.le_of_lt_succ h.isLt
  exact (shift_positive x p turn t h.val hw hk hh hx hp).mpr (hs t _ hh) j

end Grammar
end IntervalSums.Signed.Gram
