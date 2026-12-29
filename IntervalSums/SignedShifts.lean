/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedSampling
public import IntervalSums.Distribution

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Averaging over shifts without an LP index for the shift

Split each signed word coefficient uniformly over the shifts. For every
record the resulting signed sum is exactly the one constrained by its
averaged coordinate. The extra coordinates store the slacks of the
directional inequalities. They allow us to use the usual penalty bound
despite the signs of the word coefficients.
-/
namespace IntervalSums.Signed
open Classical Finset Flow
noncomputable section

variable {Ω C I : Type} [Fintype Ω] [Fintype I] (w : Ω → I → ℝ)
    (p : Ω → ℝ) (M : Ω × I → C → ℝ)

def spread (z : Ω × I) := p z.1 * w z.1 z.2

def average (f : Ω × I → ℝ) (ω : Ω) := ∑ i, w ω i * f (ω,i)

def averaged (ω : Ω) (c : C) := average w (fun z => M z c) ω

theorem spread_eval (f : Ω × I → ℝ) :
    eval (spread w p) f = eval p (average w f) := by
  simp only [spread,eval,Fintype.sum_prod_type,average,mul_sum,mul_assoc]

theorem spread_total (hw : ∀ ω, ∑ i, w ω i = 1) (hp : ∑ ω, p ω = 1) :
    ∑ z, spread w p z = 1 := by
  simp only [spread,Fintype.sum_prod_type,← mul_sum,hw,mul_one,hp]

theorem spread_positive (hp : Positive p (averaged w M)) :
    Positive (spread w p) M := by
  intro c
  rw [table,spread_eval]
  exact hp c

omit [Fintype Ω] in
theorem averaged_nonneg (hw : ∀ ω i, 0 ≤ w ω i) (hm : ∀ z c, 0 ≤ M z c)
    (ω : Ω) (c : C) : 0 ≤ averaged w M ω c :=
  sum_nonneg fun _ _ => mul_nonneg (hw _ _) (hm _ _)

theorem average_test {f : Ω × I → ℝ} (h : Observable M f) :
    Observable (averaged w M) (average w f) := by
  intro q hq
  rw [← spread_eval]
  exact h _ (spread_positive w q M hq)

theorem average_sample {S T : Type} [DecidableEq T] {G : System S T}
    (hw : ∀ ω i, 0 ≤ w ω i) (ht : ∀ ω, ∑ i, w ω i = 1)
    {L : Ω × I → Law (Flow.Tree T)} (h : Sample M L G) :
    Sample (averaged w M)
      (fun ω => Law.mix (w ω) (hw ω) (fun i => L (ω,i))) G := by
  refine ⟨fun ω => Law.mix_normal _ _ _ (ht ω) (fun _ _ => h.normal _),
    fun ω => Law.mix_support _ _ _ (fun _ _ => h.support _),?_⟩
  intro t
  simp only [Law.mix_avg]
  exact average_test w M (h.counts t)

namespace ShiftRows

variable {H K : ℕ} (a : Ω → ℕ) (h : ℕ)

def weights (H : ℕ) (_ : Ω) (_ : Fin (2^H)) : ℝ := ((2:ℝ)^H)⁻¹

omit [Fintype Ω] in
theorem nonneg (H : ℕ) (ω : Ω) (i : Fin (2^H)) : 0 ≤ weights H ω i := by
  unfold weights
  positivity

omit [Fintype Ω] in
theorem normal (H : ℕ) (ω : Ω) : ∑ i, weights H ω i = 1 := by
  simp [weights]

def center (z : Ω × Fin (2^H)) := a z.1 + z.2.val

def slack (H h K : ℕ) (ω : Ω) (j : Bool × Fin K) :=
  1 / 2^j.2.val - ∑ i : Fin (2^H),
    if Shift.Records H h K (a ω + i.val) j.1 (j.2.val+1) then weights H ω i else 0

omit [Fintype Ω] in
theorem slack_nonneg (ω : Ω) (j : Bool × Fin K) : 0 ≤ slack a H h K ω j := by
  let f (i : ℕ) := Shift.Records H h K (a ω + i) j.1 (j.2.val+1)
  apply sub_nonneg.mpr
  change (∑ i : Fin (2^H), if f i.val then ((2:ℝ)^H)⁻¹ else 0) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i => if f i then ((2:ℝ)^H)⁻¹ else 0),
    ← sum_filter,sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Shift.record_count H h K (a ω) j.2.val j.1

theorem inequalities (hp : ∑ ω, p ω = 1) (hs : Positive p (slack a H h K)) :
    ShiftInequalities (spread (weights H) p) (center a) H h K := by
  intro b i hi
  have he := hs (b,⟨i,hi⟩)
  simp only [table,eval,slack,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul,sub_nonneg] at he
  refine le_trans (le_of_eq ?_) he
  simp only [Fintype.sum_prod_type,spread,center,mul_sum,mul_ite,mul_zero]

theorem penalty (hp : ∑ ω, p ω = 1) (hs : Positive p (slack a H h K))
    {q : ℝ} (hq : 0 < q) :
    eval p (average (weights H) (fun z => Shift.penalty H h K (center a z) q)) ≤
      324 / q := by
  rw [← spread_eval]
  exact mean_penalty _ _ hq (spread_total _ _ (normal H) hp)
    (inequalities p a h hp hs)

end ShiftRows
end
end IntervalSums.Signed
