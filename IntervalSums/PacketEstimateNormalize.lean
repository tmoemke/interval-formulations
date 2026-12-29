/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueRound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Normalizing the signed tests in the rounding criterion

The sampled root weights certify nonnegative total mass. A signed
combination of total mass zero can be added in any nonnegative multiple
to a single truthful word without changing normalization.
-/
namespace IntervalSums.Signed.Sample
open Classical Finset Flow Flow.System
noncomputable section

variable {Ω C S T : Type} [Fintype Ω] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {H : System S T} {L : Ω → Law (Flow.Tree T)}
    {M : Ω → C → ℝ} (h : Sample M L H) (hr : H.RootsSeparate)

include h hr

theorem total_nonneg {p : Ω → ℝ} (hp : Positive p M) : 0 ≤ ∑ j, p j := by
  have he := signed_root_test p L H (fun _ => 1)
  simp only [mul_one,fun i => (L i).avg_const (h.normal i) 1] at he
  rw [← he]
  exact sum_nonneg fun s _ => signed_root_nonneg p L hr h.support (h.nonneg hp) s

theorem observable_normalized (hm : ∀ ω c, 0 ≤ M ω c) (f : Ω → ℝ)
    (hf : ∀ p : Ω → ℝ, (∑ ω, p ω) = 1 → Positive p M → 0 ≤ eval p f) :
    Observable M f := by
  intro p hp
  rcases (h.total_nonneg hr hp).eq_or_lt with hz|ha
  · rcases isEmpty_or_nonempty Ω with ht|hw
    · simp [eval]
    let ω := Classical.choice hw
    by_contra! hneg
    let a := (|f ω| + 1) / (-eval p f)
    have ha : 0 ≤ a := by
      unfold a
      exact div_nonneg (by positivity) (neg_nonneg.mpr hneg.le)
    let q := fun i => a * p i + if i = ω then 1 else 0
    have hq : (∑ i, q i) = 1 := by
      simp only [q,sum_add_distrib,← mul_sum,← hz]
      simp
    have hqf (g : Ω → ℝ) : eval q g = a * eval p g + g ω := by
      simp [q,eval,add_mul,mul_assoc,ite_mul,sum_add_distrib,mul_sum]
    have hn : Positive q M := by
      intro c
      rw [table,hqf]
      exact add_nonneg (mul_nonneg ha (hp c)) (hm ω c)
    have h₀ := hf q hq hn
    rw [hqf] at h₀
    have h₁ : a * (-eval p f) = |f ω| + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hneg.ne)
    linarith [le_abs_self (f ω)]
  let b := ∑ ω, p ω
  let q := fun i => b⁻¹ * p i
  have hq : (∑ i, q i) = 1 := by rw [← mul_sum]; exact inv_mul_cancel₀ ha.ne'
  have he (g : Ω → ℝ) : eval q g = b⁻¹ * eval p g := by
    simp [q,eval,mul_sum,mul_assoc]
  have hn : Positive q M := by
    intro c
    rw [table,he]
    exact mul_nonneg (inv_nonneg.mpr ha.le) (hp c)
  have hz := hf q hq hn
  rw [he] at hz
  exact nonneg_of_mul_nonneg_right hz (inv_pos.mpr ha)

end
end IntervalSums.Signed.Sample
