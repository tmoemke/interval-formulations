/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactMoment
public import IntervalSums.Weights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Mean mixed-norm loss from all failed endpoint certificates

The rank distribution need only satisfy the individual shift
inequalities. No independence of the endpoint events is required.
-/
namespace IntervalSums.TurnRead.Physical.Certification
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))

theorem moment (hn : 0 < n) (hw : d.weighted = true) (hd : ∑ v, d.μ v = 1)
    (hl : L.Normal) (hs : Shifts L m) (hM : 0 < M) (k : ℕ) :
    (∑ v, d.μ v * L.avg (fun R => error R d m M k v ^ M)) ≤
      16 * frequency k * (128 * unitError (2^m) k) ^ M := by
  have hf : 0 ≤ frequency k := by unfold frequency; positivity
  have hu : 0 ≤ unitError (2^m) k := by unfold unitError; positivity
  by_cases hk : k < Full.cap m
  · refine (mean_total d L hn hw hd hl hs hM ⟨k,hk⟩).trans ?_
    rw [mul_pow (128:ℝ),← mul_assoc]
    have h₀ : (128:ℝ) ≤ 128^M := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 128) hM
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu _)
    change 160 * frequency k ≤ _
    linarith [mul_le_mul_of_nonneg_left h₀ hf]
  simp only [error,dif_neg hk,zero_pow hM.ne',L.avg_const hl,mul_zero,sum_const_zero]
  positivity

def risk (m M : ℕ) (v : I) :=
  ∑ k ∈ range (Full.cap m+1), L.avg (fun R => error R d m M k v)

theorem risk_nonneg (m M : ℕ) (v : I) : 0 ≤ risk d L m M v :=
  sum_nonneg fun _ _ => L.avg_nonneg (fun _ _ => error_nonneg _ _ _ _ _ _)

variable [Nonempty I] {p : Mixed.Exponent}

theorem mean (hn : 0 < n) (hw : d.weighted = true) (hd : ∑ v, d.μ v = 1)
    (hl : L.Normal) (hs : Shifts L m) (hM : 0 < M) (hp : Anchor.AtMost M p) :
    Mixed.outer d.μ p (risk d L m M) ≤ 6144 / (2:ℝ)^m :=
  Anchor.mean hM d.nonneg hd hp L (Full.cap m) (by positivity)
    (fun k v R => error R d m M k v) (fun _ _ _ => error_nonneg _ _ _ _ _ _)
    (fun k hk v => error_frequency d L M v hl hs hk)
    (fun k _ => moment d L hn hw hd hl hs hM k)

variable [Fintype Z] (P : Instance n A S I Z)

omit [Nonempty I] in
theorem loss_le (hd : d.query = P.query) (m M : ℕ) (w : Z → ℝ) :
    L.avg (fun R => lostMass R P d m M w) ≤
       ∑ z, |w z| * risk d L m M (P.addr z).index := by
  let f := fun z (R : RankData n H) => ∑ k ∈ range (Full.cap m+1),
    error R d m M k (P.addr z).index
  refine (L.avg_mono (g := fun R => ∑ z, |w z| * f z R) ?_).trans_eq ?_
  · intro ω _
    refine sum_le_sum fun z _ => ?_
    split
    · rename_i h
      exact le_mul_of_one_le_right (abs_nonneg _) (covers _ d hd z h)
    exact mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => error_nonneg _ _ _ _ _ _)
  rw [L.avg_weighted_sum univ (fun z => |w z|) f]
  refine sum_congr rfl fun z _ => congrArg (|w z| * ·) ?_
  simp only [risk,f,Law.avg,mul_sum]
  exact sum_comm

theorem lostMass_bound (hn : 0 < n) (hw : d.weighted = true) (hq : d.query = P.query)
    (hμ : ∀ i, 0 < d.μ i) (hd : ∑ v, d.μ v = 1) (hl : L.Normal) (hs : Shifts L m)
    (hM : 0 < M) (hp : Anchor.AtMost M p) (w : Z → ℝ) :
    L.avg (fun R => lostMass R P d m M w) ≤
      6144 / (2:ℝ)^m * Mixed.dual (fun z => (P.addr z).index) d.μ p w := by
  let q := fun z => (P.addr z).index
  refine (loss_le d L P hq m M w).trans ?_
  rw [Mixed.group q w (risk d L m M),mul_comm]
  have he := Mixed.weighted_holder hμ p (risk_nonneg d L m M) (Mixed.density_nonneg q hμ w)
  simp only [Mixed.weighted_density q hμ] at he
  exact he.trans (mul_le_mul_of_nonneg_left (mean d L hn hw hd hl hs hM hp)
    (Mixed.dual_nonneg q hμ p w))

end
end IntervalSums.TurnRead.Physical.Certification
