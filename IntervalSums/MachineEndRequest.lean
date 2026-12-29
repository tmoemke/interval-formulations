/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineEndRate
public import IntervalSums.MachineAnchorSelect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A temporary scalar request with one representative per anchor -/
namespace IntervalSums.Machine.GramLP.Endpoint
open Lower Upper Signed.Gram Signed.Gram.Parameters
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {S A I Z : Type} {n : ℕ} (p : Request S A I Z n) (K : ℕ)


abbrev revised : Request S A I Z n :=
  { p with
    μ := fun i => (p.representative i : ℝ)
    d := { p.d with mass := p.representative, mass_eq := fun _ => rfl }
    power := temporary p.power K (1/p.ε) }

def special := change p.power n K (1/p.ε)

theorem mass (i : I) : 0 ≤ (revised p K).μ i := p.representative_nonneg i

theorem same [Fintype I] [Nonempty I] : (revised p K).model = p.model := by
  rfl

theorem location (h : special p K = true) :
    (revised p K).direct = true ∧ (revised p K).weighted = true :=
  flags p.power n K h

theorem mesh (h : special p K = true) :
    (K:ℝ)/(2:ℝ)^(revised p K).m ≤ 2^(revised p K).directOrder := by
  change (K:ℝ)/(2:ℝ)^(depth 17 (1/p.ε)) ≤ 2^(order (temporary p.power K (1/p.ε)) n (1/p.ε))
  rw [order_change p.power n K h]
  exact cover_anchors p.power n K ((one_le_div p.he).mpr p.h1) h

theorem sameN [Fintype I] [Fintype S] [Fintype A] [Fintype Z] :
    (revised p K).N = p.N := rfl

def count [Fintype I] [Fintype S] [Fintype A] [Fintype Z] :=
  Candidates.cappedBound p.power.real K p.N (1/(p.ε:ℝ)) (4 * Time.D' Candidates.degree 56)

theorem transfer_count [Fintype I] [Fintype S] [Fintype A] [Fintype Z] :
    Candidates.cappedBound (power p.power n K (1/p.ε)).real n p.N (1/(p.ε:ℝ))
      (Time.D' Candidates.degree 56) ≤ count p K := by
  have hn : 1 ≤ p.N := p.hn.trans_le (le_max_left ..)
  have ht := transfer p.power n K ((one_le_div p.he).mpr p.h1) hn (Time.D' Candidates.degree 56)
  rw [Rat.cast_div,Rat.cast_one] at ht
  exact ht

theorem revised_count [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
    (h : special p K = true) :
    (revised p K).countBound ≤ count p K := by
  have ht := transfer_count p K
  unfold special at h
  rw [power,if_pos h] at ht
  exact ht

theorem original_count [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
    (h : special p K = false) :
    p.countBound ≤ count p K := by
  have ht := transfer_count p K
  unfold special at h
  rw [power,if_neg (by rw [h]; decide)] at ht
  exact ht

end
end IntervalSums.Machine.GramLP.Endpoint
