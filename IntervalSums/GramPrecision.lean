/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLimits
public import IntervalSums.GramProgram
public import IntervalSums.TreeGramBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit precision for the Gram recurrence and all final equations
-/

namespace IntervalSums.Signed.Gram
open Flow Flow.TreeGram Flow.TreeGram.Automaton Enumerate

structure Ready {T : Type} (B u d b : ℕ) (t : Test T) : Prop where
  states : Within B t.states u
  weights : Weights t.read d b

namespace Grammar

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n k : ℕ} {S A I Z C : Type} [Fintype I] [DecidableEq A]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    (M : C → Test (TurnRead.Choice P V k)) (Y : Z → Test (TurnRead.Choice P V k))
    {m : ℕ} [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (TurnRead.Choice P V k)]
    [Fintype (Nodes n V.H (Scale.digits ε) k S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) k S)]
    [DecidablePred (TurnRead.base P V k).root]

local notation "K" => Full.cap m
local notation "G" => TurnRead.base P V k
local notation "F" => Output (Columns C n V.H K) (axes n A Z)
local notation "N" => Nodes n V.H (Scale.digits ε) k S


variable {B u v c d : ℕ}

def Precision (w : ℕ) : Prop :=
  (∀ i j : F, Fits w (((program M Y K).read (i,j)).val)) ∧
  ∀ (i j : Index C A Z n V.H K) (l : ℕ) {x : ℚ},
    Intermediate G ((tests id M Y i).read.tensor (tests id M Y j).read) l x → Fits w x

local notation "r" => exponent B n (Fintype.card Z) m u c

theorem precision
    (a : Allowance B n V.H m)
    (hz : Fintype.card Z ≤ B) (hc : Within B c v)
    (hN : Within B (Fintype.card N) 104)
    (hT : Within B (Fintype.card (TurnRead.Choice P V k)) 104)
    (h : Limits m c d (2^r))
    (hm : ∀ i, Ready B u d (2^r) (M i))
    (hy : ∀ z, Ready B u d (2^r) (Y z)) :
    Precision M Y (m := m) (B^(u+2*v+148)) := by
  have ha := a.two
  have hp := Allowance.power_le (B := B) (n := n) (m := m) (u := u) (Fintype.card Z) c
  have hx : B^104 ≤ 2^r := (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)).trans hp
  have hw : B^u ≤ 2^r := (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans hp
  have h₂ : 2 ≤ 2^r := ha.trans ((Nat.le_self_pow (by decide : 104 ≠ 0) _).trans hx)
  have he := a.exponent_le (u := u) hz hc
  have ho := Within.one (show 1 ≤ B by omega)
  have hn := Within.add ha (Within.one a.length) ho
  have hl := Within.add ha (Within.one a.height) (Within.one ha)
  have hf := ((Within.one (le_trans (by decide : 8 ≤ 60) a.room)).mul he).mul
    (Within.add ha (hn.mul hl) ho)
  have hs : Within B (8 * r * ((n+1)*(V.H+2)+1)) (u+2*v+148) :=
    Within.raise ha hf (by omega)
  have lift {x : ℚ} (ht : Fits (8 * r * ((n+1)*(V.H+2)+1)) x) :
      Fits (B^(u+2*v+148)) x :=
    ⟨ht.1.trans (Nat.pow_le_pow_right (by decide) hs),
      ht.2.trans (Nat.pow_le_pow_right (by decide) hs)⟩
  have hsM (i : C) : Fintype.card (M i).State ≤ 2^r := le_trans (hm i).states hw
  have hsY (z : Z) : Fintype.card (Y z).State ≤ 2^r := le_trans (hy z).states hw
  constructor
  · intro i j
    exact lift (program_fits M Y K h.pos h.le h.shifts h₂ le_rfl (le_trans hN hx)
      (le_trans hT hx) hsM hsY (fun i => (hm i).weights) (fun z => (hy z).weights) i j)
  · intro i j l x hi
    exact lift (program_intermediate M Y K h.pos h.le h.shifts h₂ le_rfl (le_trans hN hx)
      (le_trans hT hx) hsM hsY (fun i => (hm i).weights) (fun z => (hy z).weights) i j l hi)

end Grammar
end IntervalSums.Signed.Gram
