/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateMeasure

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Aggregate enumeration, sorting and duplicate rejection

One count covers all address tests and one frame. Separate batches
whose total lengths fit this count need at most its square in key
comparisons, including the cost of terminal visits.
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  TurnRead.Physical TurnRead.Physical.Direct Enumerate
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M N u e : ℕ} {Q : ℝ} {S A I Z : Type} [Fintype I] [Fintype Z]
    {small : Bool}

def charge (x : ℕ) := x + x^2

theorem charges {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Flat (X i)]
    (v : ∀ i, List (X i)) {x : ℕ} (h : ∑ i, (v i).length ≤ x) :
    ∑ i, ((v i).length + (Flat.arrange (v i)).2) ≤ charge x := by
  rw [sum_add_distrib]
  exact Nat.add_le_add h (Flat.arrange_total v h)

namespace Room

theorem frame (R : Room n m M N Q u small) (e : ℕ) :
    Within (2^u) (FramePlan.proposals m M e) (1004*e) := by
  have hs : Within (2^u) (Fintype.card (PhysicalSeeds m M)) 1 :=
    Within.one (Nat.card_eq_fintype_card.symm.trans_le R.seed)
  have hl : Within (2^u) (LayerPlan.proposals m M) 1003 := by
    apply (LayerPlan.proposals_bound m M).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have := R.grid
    have := R.envelope
    omega
  exact (hs.mul hl).pow e

theorem with_frame (R : Room n m M N Q u small) (e : ℕ) {x : ℕ}
    (h : Within (2^u) x 300) :
    charge (x + FramePlan.proposals m M e) ≤ 2^((3*(301+1004*e)+1)*u) := by
  let k := 301+1004*e
  have hh : Within (2^u) (x + FramePlan.proposals m M e) k :=
    Within.raise R.two (Within.add R.two h (R.frame e)) (by unfold k; omega)
  have hc : Within (2^u) (charge (x + FramePlan.proposals m M e)) (3*k+1) :=
    Within.raise R.two (Within.add R.two hh (hh.pow 2)) (by omega)
  rw [Nat.mul_comm _ u,pow_mul]
  exact hc

variable (hn : 0 < n) (hN : n ≤ N)
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)
    (hi : Fintype.card I ≤ N) (hz : Fintype.card Z ≤ N)
    (he : 0 < ε) (hε : 1/ε ≤ Q)

include hn hN hi hz he hε

theorem localWork_bound (R : Room n m M N Q u false) :
    Within (2^u) (localWork m M P V μ hμ weighted) 300 := by
  have hH := R.shape V hN hi he hε
  have ha := R.directWork_bound hn hN P V μ hμ weighted hz
  have hs := R.siteWork_bound hn hN (heights P V μ hμ weighted) hH
  have hf := Within.add R.two ((R.items hi).mul (Within.one R.two)) (R.items hz)
  exact Within.raise R.two
    (Within.add R.two (Within.add R.two (Within.add R.two ha hs) hf) R.one) (by decide)

theorem codedWork_bound (R : Room n m M N Q u true) :
    Within (2^u) (codedWork m M P V μ hμ) 300 := by
  have hH := R.shape V hN hi he hε
  have ha := R.pairWork_bound hn hN P V μ hμ hz hH
  have hs := R.siteWork_bound hn hN (heights P V μ hμ false) hH
  have hI := (R.items hi).mul (Within.one R.two)
  have hc := Within.add R.two (R.sites hN hH) hI
  have hf := Within.add R.two hI (R.items hz)
  exact Within.raise R.two (Within.add R.two
    (Within.add R.two (Within.add R.two (Within.add R.two ha hs) hc) hf) R.one) (by decide)

end Room
end
end IntervalSums.Signed.Gram.Candidates
