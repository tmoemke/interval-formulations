/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Mixed-norm budget for the unsampled exact scores

A law of rank vectors with the individual shift inequalities pays
the preliminary error, the retained-resolution error, all discarded
interactions, and all missed endpoint certificates.
-/
namespace IntervalSums.TurnRead.Physical.Certification
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))

variable [Fintype Z] (P : Instance n A S I Z) {p : Mixed.Exponent}

def expenses (ε : ℝ) (m M : ℕ) (w : Z → ℝ) :=
  3 * ε / 8 * IntervalSums.mass w + R.penalty P d.levels w m / 9 + lostMass R P d m M w

omit [Fintype I] in
theorem penalty_avg (hl : L.Normal) (hs : Shifts L m) (w : Z → ℝ) :
    L.avg (fun R => R.penalty P d.levels w m / 9) ≤
      36 / (2:ℝ)^m * IntervalSums.mass w := by
  have hn : ∑ i, L.weight i = 1 := by simpa [Law.Normal,Law.avg] using hl
  have he : L.avg (fun R => R.penalty P d.levels w m / 9) =
      L.avg (fun R => R.penalty P d.levels w m) / 9 := by
    simp only [Law.avg,sum_div,mul_div_assoc]
  rw [he]
  unfold RankData.penalty budget
  rw [L.avg_weighted_sum univ (fun z => |w z|)
    (fun z R => Shift.penalty H (RankData.level P d.levels z) (Full.cap m) (R.center P z) (2^m)),
    sum_div,IntervalSums.mass,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_div_assoc,mul_comm (36 / (2:ℝ)^m)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hc := mean_penalty L.weight _ (q := (2:ℝ)^m) (by positivity) hn
    (hs _ (d.levels.height_le (P.addr z).index) (P.addr z).cut)
  exact (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring)

variable [Nonempty I]

theorem expenses_avg {ε : ℝ} (hε : 0 < ε) (hn : 0 < n) (hq : d.query = P.query)
    (hμ : ∀ i, 0 < d.μ i) (hd : ∑ v, d.μ v = 1) (hl : L.Normal) (hs : Shifts L m)
    (hM : 0 < M) (hcase : (d.weighted = true ∧ Anchor.AtMost M p) ∨
      (d.weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) (w : Z → ℝ) :
    L.avg (fun R => expenses R d P ε m M w) ≤
      (3 * ε / 8 + 6180 / (2:ℝ)^m) * Mixed.dual (fun z => (P.addr z).index) d.μ p w := by
  let q := fun z => (P.addr z).index
  have hb : L.avg (fun R => lostMass R P d m M w) ≤ 6144 / (2:ℝ)^m * Mixed.dual q d.μ p w := by
    rcases hcase with ⟨hw,hp⟩|⟨hw,hp⟩
    · exact lostMass_bound d L P hn hw hq hμ hd hl hs hM hp w
    have hz (R : RankData n H) : lostMass R P d m M w = 0 :=
      sum_eq_zero fun z _ => if_neg (lost_physical R d hn hw (one_le_pow₀ (by norm_num))
        le_rfl hp z)
    simp only [hz,L.avg_const hl]
    exact mul_nonneg (by positivity) (Mixed.dual_nonneg _ hμ _ _)
  have hm : IntervalSums.mass w ≤ Mixed.dual q d.μ p w :=
    Mixed.mass_le_dual q w hμ hd p
  unfold expenses
  rw [L.avg_add,L.avg_add,L.avg_const hl]
  refine (add_le_add (add_le_add (le_refl _) (penalty_avg d L P hl hs w)) hb).trans ?_
  rw [← add_mul]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 3 * ε / 8 + 36 / (2:ℝ)^m)) _).trans_eq (by unfold q; ring)

end
end IntervalSums.TurnRead.Physical.Certification
