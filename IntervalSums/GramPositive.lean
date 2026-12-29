/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarksMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Decoding nonnegative mixtures of arbitrary legal derivations

The empirical law of the trees already has the desired letter marginals
and shift bounds. The projected rank vector is the one decoded on that
very tree. Thus no resampling error has to be paid, even when the trees
are different from the exact shifted derivations of the word LP.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

private def identityOn {U T : Type} (G : System U T) : Projection G G where
  state := id
  tuple := id
  src _ := rfl
  kids t := by simp only [id_eq]; cases G.kids t <;> rfl
  root _ h := h

private theorem identity_tree {T : Type} (x : Flow.Tree T) : x.map id = x := by
  induction x <;> simp_all [Flow.Tree.map]

variable {n k m M : ℕ} {S A I Z C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] {B : C → Test (Choice P V k)}
    {s : Legal (base P V k) → ℝ} (h : Admissible P V m B s) (hp : ∀ ω, 0 ≤ s ω)

local notation "Ω" => Legal (base P V k)
local notation "q₀" => identityOn (base P V k)
local notation "R₀" => projectedRanks q₀
local notation "X₀" => legalRanks (k := k) P V
local notation "K₀" => (⟨Ω,inferInstance,s,hp,Subtype.val⟩ : Law (Flow.Tree (Choice P V k)))

include h in
private theorem empirical : Projective s q₀ K₀ := by
  refine ⟨?_,fun i _ => i.property,fun _ => rfl⟩
  simpa only [Law.Normal,Law.avg,mul_one] using h.1

omit [Fintype (Legal (base P V k))] in
private theorem empirical_rank (ω : Ω) : R₀ ω.val = X₀ ω := by
  unfold projectedRanks
  have hx := (q₀).accepted ω.property
  rw [dif_pos hx]
  exact congrArg (X₀) (Subtype.ext (identity_tree ω.val))

private theorem empirical_avg (f : RankData n V.H → ℝ) :
    (K₀).avg (fun x => f (R₀ x)) = eval s (fun ω => f (X₀ ω)) := by
  change ∑ ω : Ω, s ω * f (R₀ ω.val) = _
  simp only [empirical_rank,eval]

variable [Fintype Z] [Nonempty I] [DecidableEq A] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (w : Z → ℝ) (p : Mixed.Exponent) (hk : Full.cap m ≤ k)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hn : 0 < n) (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hprec : 96192 ≤ (2:ℝ)^m * ε)

local notation "indexAt" => fun z => (P.addr z).index

include h hp hk hε hε' hn hμ' hs hprec

theorem Admissible.local_nonneg (weighted : Bool) (hM : 0 < M)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M)) :
    Decoding P s (emissionsAt P V) w (localProxy P V μ hμ weighted m M X₀ w)
      (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  have hr := empirical h hp
  let x₀ := h.word.some.val
  refine hr.estimate h hk μ hμ weighted x₀ w _
    hε hn hμ' hs hM hprec hcase (fun x => rawTotal P V μ hμ weighted m M (R₀ x) w)
    (fun x => exactTotal P V μ hμ weighted m M (R₀ x) w) ?_
    (fun _ _ => rawTotal_error P V μ hμ weighted m M _ w) ?_
  · have hd := local_mean_diff P V μ hμ weighted m M K₀ R₀ w hr.normal (hr.rank_shifts h hk)
    have he : (K₀).avg (localProxy P V μ hμ weighted m M R₀ w) =
        eval s (localProxy P V μ hμ weighted m M X₀ w) :=
      empirical_avg hp (fun R => localProxy P V μ hμ weighted m M id w R)
    rw [he] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (mass_nonneg w))
  intro j hj
  let R := R₀ ((K₀).draw j)
  refine (abs_sub_le _ (∑ z, w z * R.checked P (Scale.levels P V) z) _).trans ?_
  rw [Certification.expenses,add_assoc]
  exact add_le_add (projected_checked q₀ x₀ (hr.support j hj) hε hε' w)
    (exactTotal_error P V μ hμ weighted m M R w)

theorem Admissible.coded_nonneg (b : Site.CoverSeed n m)
    (hm : 0 < m) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hb : SeedBounds P V μ hμ m M X₀ s w b) :
    Decoding P s (emissionsAt P V) w (codedProxy P V μ hμ m M X₀ w b)
      (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  have hr := empirical h hp
  let D := heights P V μ hμ false
  let α := Mixed.alpha (indexAt) w
  let loss (R : RankData n V.H) :=
    ∑ G : Site n V.H m, if G.Realized R then G.codedLoss D α b M else 0
  let bill (R : RankData n V.H) :=
    ∑ G : Site n V.H m, G.codedBudget R D α b M
  have hl := (empirical_avg hp loss).trans_le hb.1
  have hc := (empirical_avg hp bill).trans_le hb.2
  have hd := coded_mean_diff P V μ hμ m M K₀ R₀ w b hr.normal (hr.rank_shifts h hk) hn hu hm hl hc
  have he : (K₀).avg (codedProxy P V μ hμ m M R₀ w b) =
      eval s (codedProxy P V μ hμ m M X₀ w b) :=
    empirical_avg hp (fun R => codedProxy P V μ hμ m M id w b R)
  rw [he] at hd
  apply hr.physical_estimate h hk μ hμ h.word.some.val w _ hε hε' hn hμ' hs hu hprec
  exact hd.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (mass_nonneg w))

end
end IntervalSums.TurnRead.Physical.Build
