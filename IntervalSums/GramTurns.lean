/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTests
public import IntervalSums.TurnRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Letter indicators and rank suffixes as rational automata

All observations here use two states. A suffix read at height zero
counts only the first tuple of a string of zero arcs.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated

variable {n H D K k h : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

abbrev Decor (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (H D : ℕ) (W : Rules B) := Decorated.Tuple P X δ H D W

variable (f : Fin n → A → ℚ)

def emitAt (t : Decor P X δ H D W) : ℚ :=
  match t.val.1.val.2.1 with
  | .take i a => f i a
  | _ => 0

def emissions : Automaton (Decor P X δ H D W) Bool := additive (emitAt f)

theorem emissions_value (x : Tree (Decor P X δ H D W)) :
    ((emissions f).value x : ℝ) =
      (forget x).total (Ordinary.emit (fun i a => (f i a : ℝ))) := by
  rw [← total_base]
  refine additive_total_eq _ _ (fun t => ?_) _
  unfold emitAt Ordinary.emit
  cases h : t.val.1.val.2.1 <;> simp [Ordinary.move,base,h]

theorem emissions_decoded {x : Tree (Decor P X δ H D W)}
    (hx : (grammar P X δ H D W).Accepted x) :
    ((emissions f).value x : ℝ) = ∑ i, (f i ((decode hx).choose i) : ℝ) := by
  rw [emissions_value]
  have h := (decode hx).choose_spec.2.2.2 (fun i a => (f i a : ℝ))
  rw [total_output] at h
  exact add_right_cancel h


def letter [DecidableEq A] (ia : Fin n × A) : Automaton (Decor P X δ H D W) Bool :=
  emissions (fun i a => if i = ia.1 ∧ a = ia.2 then 1 else 0)

theorem letter_value [DecidableEq A] (ia : Fin n × A)
    {x : Tree (Decor P X δ H D W)} (hx : (grammar P X δ H D W).Accepted x) :
    ((letter ia).value x : ℝ) = letters (decode hx).choose ia := by
  rw [letter,emissions_decoded _ hx]
  simp [letters,apply_ite,ite_and]

variable (turn : B → Fin (2^k)) (t : Fin (n+1)) (h : ℕ) (g : Fin (2^K) → ℚ)

def priceAt (v : Decor P X δ H D W) : ℚ :=
  let s := v.val.1.val.1
  match v.val.2.1 with
  | none => 0
  | some b =>
      if s.level.val = h ∧ s.lo.val ≤ t.val ∧ t.val < s.hi.val+1 then
        g ⟨(turn b).val % 2^K,Nat.mod_lt _ (Nat.two_pow_pos K)⟩
      else 0

def readAt : Automaton (Decor P X δ H D W) Bool := additive (priceAt turn t h g)

theorem priceAt_eq (v : Decor P X δ H D W) : (priceAt turn t h g v : ℝ) =
    observe (TurnRead.localRead turn h t.val (fun b => (g b : ℝ))) v := by
  simp only [observe,TurnRead.localRead,priceAt,base,Ordinary.src,Turns.memory]
  cases v.val.2.1 <;> simp only [apply_ite (fun x : ℚ => (x : ℝ)),Rat.cast_zero]


theorem readAt_value (hw : TurnRead.Carries W turn) (hk : K ≤ k) (hh : h ≤ H+1)
    {x : Tree (Decor P X δ H D W)} (hx : (grammar P X δ H D W).Accepted x) :
    (readAt turn t h g).value x = g (Turns.memory K (TurnRead.rank x t / 2^h)) := by
  apply Rat.cast_injective (α := ℝ)
  rw [readAt,additive_total_eq _ _ (priceAt_eq turn t h g)]
  exact TurnRead.read turn t _ hw hk hh hx

end IntervalSums.Flow.TreeGram.Automaton
