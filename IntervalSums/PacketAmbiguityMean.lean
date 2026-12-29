/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAmbiguityMoment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Mean mixed-norm ambiguity on a shifted rank law

The factor eight in the application of the moment bound accounts
for the normalization by the number of mark slots. Physical grid
cells have no ambiguity and need no condition on the exponent.
-/
namespace IntervalSums.TurnRead.Physical.Ambiguity
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor Certification
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))


theorem moment (hn : 0 < n) (hw : d.weighted = true) (hd : ∑ v, d.μ v = 1)
    (hl : L.Normal) (hs : Shifts L m) (hM : 0 < M) (k : ℕ) :
    (∑ v, d.μ v * L.avg (fun R => error R d m M k v ^ M)) ≤
      16 * frequency k * (128 * unitError (8 * 2^m) k) ^ M := by
  have hf : 0 ≤ frequency k := by unfold frequency; positivity
  have hu : 0 ≤ unitError (2^m) k := by unfold unitError; positivity
  by_cases hk : k < Full.cap m
  · refine (mean_total d L hn hw hd hl hs hM ⟨k,hk⟩).trans ?_
    rw [show 128 * unitError (8 * 2^m) k = 16 * unitError (2^m) k by
      unfold unitError; ring,mul_pow (16:ℝ),← mul_assoc]
    have h₀ : (16:ℝ) ≤ 16^M := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hM
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu _)
    change 160 * frequency k ≤ _
    linarith [mul_le_mul_of_nonneg_left h₀ hf]
  simp only [error,dif_neg hk,zero_pow hM.ne',L.avg_const hl,mul_zero,sum_const_zero]
  unfold unitError frequency
  positivity

def risk (m M : ℕ) (v : I) :=
  ∑ k ∈ range (Full.cap m+1), L.avg (fun R => error R d m M k v)

theorem risk_nonneg (m M : ℕ) (v : I) : 0 ≤ risk d L m M v :=
  sum_nonneg fun _ _ => L.avg_nonneg (fun _ _ => error_nonneg _ _ _ _ _ _)

variable [Nonempty I] {p : Mixed.Exponent}

theorem mean (hn : 0 < n) (hw : d.weighted = true) (hd : ∑ v, d.μ v = 1)
    (hl : L.Normal) (hs : Shifts L m) (hM : 0 < M) (hp : Anchor.AtMost M p) :
    Mixed.outer d.μ p (risk d L m M) ≤ 6144 / (8 * (2:ℝ)^m) :=
  Anchor.mean hM d.nonneg hd hp L (Full.cap m) (by positivity)
    (fun k v R => error R d m M k v) (fun _ _ _ => error_nonneg _ _ _ _ _ _)
    (fun k hk v => error_frequency d L M v hl hs hk)
    (fun k _ => moment d L hn hw hd hl hs hM k)

variable [Fintype Z] (P : Instance n A S I Z)

def cost (m M : ℕ) (v : I) := ∑ k ∈ range (Full.cap m+1), error R d m M k v

def expenses (m M : ℕ) (w : Z → ℝ) :=
  R.penalty P d.levels w m / 18 + 4 * ∑ z, |w z| * cost R d m M (P.addr z).index

theorem cost_bound (hn : 0 < n) (hμ : ∀ i, 0 < d.μ i) (hd : ∑ v, d.μ v = 1)
    (hl : L.Normal) (hs : Shifts L m) (hM : 0 < M)
    (hcase : (d.weighted = true ∧ Anchor.AtMost M p) ∨
      (d.weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) (w : Z → ℝ) :
    L.avg (fun R => ∑ z, |w z| * cost R d m M (P.addr z).index) ≤
      6144 / (8 * (2:ℝ)^m) * Mixed.dual (fun z => (P.addr z).index) d.μ p w := by
  let q := fun z => (P.addr z).index
  rcases hcase with ⟨hw,hp⟩|⟨hw,hp⟩
  · have he (v : I) : L.avg (fun R => cost R d m M v) = risk d L m M v := by
      simp only [risk,cost,Law.avg,mul_sum]
      exact sum_comm
    rw [L.avg_weighted_sum univ (fun z => |w z|) (fun z R => cost R d m M (P.addr z).index)]
    simp only [he]
    rw [Mixed.group q w (risk d L m M),mul_comm]
    have hg := Mixed.weighted_holder hμ p (risk_nonneg d L m M) (Mixed.density_nonneg q hμ w)
    simp only [Mixed.weighted_density q hμ] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (mean d L hn hw hd hl hs hM hp)
      (Mixed.dual_nonneg q hμ p w))
  simp only [cost,fun R => error_physical R d hn hw hp,sum_const_zero,mul_zero,L.avg_const hl]
  exact mul_nonneg (by positivity) (Mixed.dual_nonneg _ hμ _ _)

theorem expenses_avg (hn : 0 < n) (hμ : ∀ i, 0 < d.μ i) (hd : ∑ v, d.μ v = 1)
    (hl : L.Normal) (hs : Shifts L m) (hM : 0 < M)
    (hcase : (d.weighted = true ∧ Anchor.AtMost M p) ∨
      (d.weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) (w : Z → ℝ) :
    L.avg (fun R => expenses R d P m M w) ≤
      3090 / (2:ℝ)^m * Mixed.dual (fun z => (P.addr z).index) d.μ p w := by
  let q := fun z => (P.addr z).index
  have hm : IntervalSums.mass w ≤ Mixed.dual q d.μ p w :=
    Mixed.mass_le_dual q w hμ hd p
  have hc := (penalty_avg d L P hl hs w).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  have he (r : ℝ) : r / 18 = 1/2 * (r/9) := by ring
  simp only [expenses,he,L.avg_add,L.avg_scale]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
    (mul_le_mul_of_nonneg_left (cost_bound d L P hn hμ hd hl hs hM hcase w)
      (by norm_num))).trans_eq ?_
  unfold q
  ring

end
end IntervalSums.TurnRead.Physical.Ambiguity
