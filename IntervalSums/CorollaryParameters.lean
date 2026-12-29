/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryChoice
public import IntervalSums.PacketAll

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size parameters when the number of anchors replaces word length

The catalogue size theorem is stated using the physical length n.
For a smaller anchor cap we invoke it at an auxiliary exponent with
the same moment. This changes neither the requested norm nor the LP.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace HeightCap

variable {n k : ℕ} {Q : ℝ} (p : Exponent)

theorem beta_mono (hQ : 0 < Q) (h : k ≤ n) : beta p k Q ≤ beta p n Q := by
  have he := log_mono (by positivity : 0 < (1:ℝ) + k/Q)
    (add_le_add (le_refl 1) (div_le_div_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr h) hQ.le))
  cases p with
  | one | finite => exact min_le_min le_rfl he
  | infty => exact he

theorem rate_mono (hQ : 0 < Q) (h : k ≤ n) : rate p k Q ≤ rate p n Q :=
  log_mono (by linarith [beta_nonneg p k hQ])
    (add_le_add (le_refl _) (beta_mono p hQ h))

theorem auxiliary_exponent (hQ : 1 ≤ Q) (h : k ≤ n) (hb : beta p k Q ≤ Real.sqrt Q) :
    ∃ r : Exponent, moment r n Q = moment p k Q ∧
      beta r n Q ≤ Real.sqrt Q ∧ rate r n Q ≤ 2 * rate p k Q := by
  have hq := zero_lt_one.trans_le hQ
  have hr := rate_one p k hq
  rcases le_or_gt (beta p k Q) 1 with hm|hm
  · have hu : beta .one n Q ≤ 1 := min_le_left ..
    have hc (r : Exponent) (i : ℕ) (he : beta r i Q ≤ 1) : moment r i Q = 2 := by
      exact max_eq_left (Nat.ceil_le.mpr (by push_cast; linarith))
    refine ⟨.one,(hc _ _ hu).trans (hc _ _ hm).symm,hu.trans ?_,?_⟩
    · simpa using Real.sqrt_le_sqrt hQ
    have hl := log_mono (by linarith [beta_nonneg .one n hq] :
      0 < 2 + beta .one n Q) (show 2 + beta .one n Q ≤ (2:ℝ)^2 by linarith)
    rw [log_dyadic] at hl
    unfold rate at *
    push_cast at hl
    linarith
  · let r := Exponent.finite _ hm
    have he : beta r n Q = beta p k Q := by
      refine min_eq_left ((beta_mono p hq h).trans ?_)
      cases p with
      | one | finite => exact min_le_right ..
      | infty => exact le_rfl
    refine ⟨r,by rw [moment,moment,he],he.trans_le hb,?_⟩
    rw [rate,he]
    change rate p k Q ≤ _
    linarith

end HeightCap

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (ν : I → ℝ) (p : Mixed.Exponent) {Q : ℝ}

theorem anchorParameters (hn : 0 < n) (hν : ∀ i, 0 < ν i)
    (ha : HeightCap P.query (Scale.levels P V) k) (hQ : 1 ≤ Q)
    (hb : beta p k Q ≤ Real.sqrt Q) :
    ∃ (r : Exponent) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool),
      beta r n Q ≤ Real.sqrt Q ∧ rate r n Q ≤ 2 * rate p k Q ∧
      AnchorCase (heights P V μ hμ weighted) ν p (height 17 Q) (moment r n Q) := by
  have hp := zero_lt_one.trans_le hQ
  rcases le_total n k with h|h
  · have hr := HeightCap.rate_mono p hp h
    exact ⟨p,ν,fun i => (hν i).le,weightedCase p n Q,
      (HeightCap.beta_mono p hp h).trans hb,by linarith [rate_one p k hp],
      Or.inl ⟨rfl,(weightedCase_spec p n hp (cover 17 hQ)).imp
        (fun x => ⟨congrArg EndpointMode.ordinary x.1,x.2⟩)
        (fun x => ⟨congrArg EndpointMode.ordinary x.1,x.2⟩)⟩⟩
  obtain ⟨r,he,hu,hr⟩ := HeightCap.auxiliary_exponent p hQ h hb
  obtain ⟨μ,hμ,hx⟩ := anchorChoice P V ν p hn hν ha hp (cover 17 hQ)
  exact ⟨r,μ,hμ,true,hu,hr,he.symm ▸ hx⟩

theorem anchor_size {r : Exponent} {N : ℕ} (C : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hr : rate r n Q ≤ 2 * rate p k Q) :
    (2:ℝ)^(C * (Q * rate r n Q)) * (N:ℝ)^C ≤
      (2:ℝ)^((↑(C+C : ℕ) : ℝ) * (Q * rate p k Q)) * (N:ℝ)^(C+C) := by
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (pow_le_pow_right₀ (by exact_mod_cast hN) (Nat.le_add_right C C)) (by positivity)
    (by positivity)
  have := mul_le_mul_of_nonneg_left hr (show 0 ≤ (C:ℝ) * Q by positivity)
  push_cast
  linarith

end
end IntervalSums.TurnRead.Physical
