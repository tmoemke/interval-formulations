/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPrecision
public import IntervalSums.GramRationalGateOffer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One state bound for all Gram tests

The large state space of a gated frame only occurs in the main
columns. The supplemental and score tests use powers at most 225.
Both families can therefore share the same operation allowance.
-/
namespace IntervalSums.Signed.Gram
open Flow.TreeGram Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

noncomputable def readerPower := packetConstant + 225

variable {B n H m d b : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M E k : ℕ}

theorem gated_ready [DecidableEq (Decor P X δ H E (TurnRead.rules k))]
    (a : Allowance B n H m) (hd : 0 < d) (hb : d ≤ b)
    (v : Decor P X δ H E (TurnRead.rules k)) (g : Test (Decor P X δ H E (TurnRead.rules k)))
    (Q : FramePlan n m M 16) (p : Q.Column)
    (hs : g.states ≤ 2 ^ (ExpandedPositions.width 16 m * Full.cap m * 5))
    (hw : Bits g.read) : Ready B readerPower d b (gated v g Q.read p) := by
  constructor
  · exact (gated_states (m := m) v g Q.read hs p (Q.read_states p)).trans
      (Enumerate.Within.raise a.two (a.packet packetConstant) (Nat.le_add_right _ _))
  exact (gated_bits v g Q.read hw p (Q.read_bits p)).weights hd hb

end IntervalSums.Signed.Gram

namespace IntervalSums.Signed.Gram
open Flow.TreeGram.Automaton Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {B n H m d b c : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M D k : ℕ}

theorem Allowance.reader (a : Allowance B n H m) {u v : ℕ}
    (hv : Enumerate.Within B v u) (hu : u ≤ 225) :
    Enumerate.Within B v readerPower :=
  Enumerate.Within.raise a.two hv (hu.trans (Nat.le_add_left _ _))

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

theorem fee_ready (a : Allowance B n H m) (l : Limits m c d b)
    (T : ℕ → ℕ → ℚ) (level : I → ℕ) (anchor : I × Bool → ℕ)
    (cut : Z → Fin (n+1)) (h : Z → ℕ) (j : (I × Bool) ⊕ Z) :
    Ready B readerPower d b (Incidence.feeTest m M T level anchor cut h j : Test Tuple) :=
  ⟨(Incidence.feeTest_states (P := P) (X := X) (δ := δ) (H := H) (E := D) (k := k)
    m M T level anchor cut h j).trans (a.reader a.fee (by decide)),
   Incidence.feeTest_weights m M T level anchor cut h l.pos l.grid l.fees j⟩

theorem site_ready [Fintype I] (a : Allowance B n H m) (l : Limits m c d b)
    (E : Heights n I H) (j : TurnRead.Physical.Direct.SiteColumns m M E) :
    Ready B readerPower d b (Incidence.siteTest m M E j : Test Tuple) :=
  ⟨(Incidence.siteTest_states (P := P) (X := X) (δ := δ) (E := D) (k := k)
    m M E j).trans (a.reader a.site (by decide)),
   (Incidence.siteTest_bits (P := P) (X := X) (δ := δ) (E := D) (k := k)
    m M E j).weights l.pos l.le⟩

variable [Fintype I] [Fintype Z] {L : Levels I H} {w : Z → ℝ}
    (F : Enumerate.PriceData P L w) (T : ℕ → ℕ → ℚ) (E : Heights n I H)
    (ht : ∀ h i, (T h i : ℝ) = E.T h i)
    (hn : 0 < n) (a : Allowance B n H m)
    (ho : F.Oracle m b c) (hs : ∀ z, Enumerate.Bits b (F.scale z))

local notation "bound" => 2^exponent B n (Fintype.card Z) m readerPower c
local notation "div" => divisor (Literal.prices F m) (m + Full.cap m)

include hn ht a ho hs

theorem output_ready (M : ℕ) (z : Z) :
    Ready B readerPower div bound (Literal.output F z (T (F.level z)) M m : Test Tuple) := by
  constructor
  · have h := Literal.output_states (X := X) (δ := δ) (D := D) (k := k)
      F z (T (F.level z)) M E hn (ht _) m
    exact h.trans (a.reader (Literal.output_fits a.enough a.length a.marks a.subsets a.turns)
      (by decide))
  exact Literal.output_weights F z _ M (m+Full.cap m) ho hs (limits F B readerPower ho hs).scores

/-- Only the supplemental and main tests remain once score precision is known. -/
theorem ready_with_output {C : Type} (M : ℕ) (R : C → Test Tuple)
    (hr : ∀ d v, Limits m c d v → ∀ i, Ready B readerPower d v (R i)) :
    ∃ d, Limits m c d bound ∧ (∀ i, Ready B readerPower d bound (R i)) ∧
      ∀ z, Ready B readerPower d bound (Literal.output F z (T (F.level z)) M m : Test Tuple) := by
  have l := limits F B readerPower ho hs
  exact ⟨_,l,hr _ _ l,fun z => output_ready F T E ht hn a ho hs M z⟩

end IntervalSums.Signed.Gram
