/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretDirect
public import IntervalSums.GramInterpretMarks
public import IntervalSums.GramInterpretExpense
public import IntervalSums.GramInterpretRound
public import IntervalSums.UniformSampleBill
public import IntervalSums.UniformSiteCharges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparison for packet samplers

For ordinary headers the shift inequalities pay for all eligible sites.
For compressed headers the two signed costs of the endpoint seed are transported
by the additive site fees. On the enlarged sampler only the bound
for mark searches and the cost of replacing sampled scores by their
seeded values have to be supplied separately.
-/
namespace IntervalSums.TurnRead.Physical.Build.Enlarged
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k m M r e : ℕ} {S A I Z C U T J : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ} {G : System U T}
    {q : Projection G (base P V k)} {A₀ : Layout n m M r e (Legal (base P V k)) J}
    {D : Choice P V k → A₀.Choices T}
    (E : Layout.Edges q (fun ω : Legal (base P V k) => ω.val) D)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => A₀.records ω j))
    (h : Admissible P V m B s) (hk : Full.cap m ≤ k)
    [Fintype Z] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (w : Z → ℝ) (b : Site.CoverSeed n m)

local notation "K₀" => (feasible E ho h).law
local notation "D₀" => heights P V μ hμ false
local notation "R₀" => projectedRanks q
local notation "X₀" => legalRanks (k := k) P V
local notation "indexAt" => fun z => (P.addr z).index
local notation "α₀" => Mixed.alpha (indexAt) w
local notation "mode" => EndpointMode.coded (Site.rule D₀ α₀ b)
local notation "D₁" => heights P V μ hμ mode
local notation "loss" => fun R => ∑ G : Site n V.H m, if G.Realized R then G.codedLoss D₀ α₀ b M else 0
local notation "bill" => fun R => ∑ G : Site n V.H m, G.codedBudget R D₀ α₀ b M

theorem transfer_seed (hb : SeedBounds P V μ hμ m M X₀ s w b)
    (hf : ∀ F : Fee n m, ∃ f : T → ℝ, ∀ x : Flow.Tree T, G.Accepted x → Witnessed D x →
      x.total f = Site.tally (R₀ x) D₁ M F) :
    (K₀).avg (fun x => (loss) (R₀ x)) ≤ 480 / (2:ℝ)^m * Grid.total α₀ ∧
    (K₀).avg (fun x => (bill) (R₀ x)) ≤ 516 / (2:ℝ)^m * Grid.total α₀ := by
  have he (F : Fee n m) : (K₀).avg (fun x => Site.tally (R₀ x) D₁ M F) =
      eval s (fun ω => Site.tally (X₀ ω) D₁ M F) := by
    obtain ⟨f,hf⟩ := hf F
    exact tally E ho h (fun R => Site.tally R D₁ M F) f hf
  have hl := he (mismatchFee D₀ α₀)
  have hc := he (budgetFee D₀ α₀)
  simp_rw [tally_loss P V μ hμ α₀ b M] at hl
  simp_rw [tally_budget P V μ hμ α₀ b M] at hc
  exact ⟨hl.trans_le hb.1,hc.trans_le hb.2⟩

include hk

variable [Nonempty I] [DecidableEq A] (p : Mixed.Exponent) (seed : Flow.Tree T → PhysicalSeeds m M)

local notation "sampled" => fun x => ∑ z, w z * codedValue P V μ hμ α₀ b (R₀ x) (seed x) z
local notation "target" => fun x => ∑ z, w z * rawPayoff P V μ hμ false m M (R₀ x) z
  (rankSelection P V μ hμ false m M (R₀ x) z)
local notation "search" => fun x => markCharges P V μ hμ α₀ b (R₀ x) (seed x) w

theorem local_decoding (weighted : Bool) (hε : 0 < ε) (hε' : ε ≤ 1) (hn : 0 < n)
    (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hprec : 96192 ≤ (2:ℝ)^m * ε)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))
    (hscore : |eval s (localProxy P V μ hμ weighted m M X₀ w) -
        (K₀).avg (fun x => rawTotal P V μ hμ weighted m M (R₀ x) w)| ≤
        2754 / (2:ℝ)^m * IntervalSums.mass w) :
    Decoding P s (emissionsAt P V) w (localProxy P V μ hμ weighted m M X₀ w)
      (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  let x₀ := h.word.some.val
  refine (projective E ho h).estimate h hk μ hμ weighted x₀ w _
    hε hn hμ' hs hM hprec hcase _
    (fun x => exactTotal P V μ hμ weighted m M (R₀ x) w) hscore
    (fun _ _ => rawTotal_error P V μ hμ weighted m M _ w) ?_
  intro j hj
  let R := R₀ ((K₀).draw j)
  refine (abs_sub_le _ (∑ z, w z * R.checked P (Scale.levels P V) z) _).trans ?_
  rw [Certification.expenses,add_assoc]
  exact add_le_add (projected_checked q x₀ ((feasible E ho h).supports j hj) hε hε' w)
    (exactTotal_error P V μ hμ weighted m M R w)

theorem sampled_local_decoding (weighted : Bool) (hε : 0 < ε) (hε' : ε ≤ 1) (hn : 0 < n)
    (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hprec : 96192 ≤ (2:ℝ)^m * ε)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))
    (hmk : (K₀).avg (searches P V R₀ w μ hμ weighted seed) ≤ 4 * (K₀).avg
      (fun x => ∑ G : Site n V.H m, G.budget (R₀ x) (heights P V μ hμ weighted) M α₀))
    (hscore : |eval s (localProxy P V μ hμ weighted m M X₀ w) -
        (K₀).avg (fun x => ∑ z, w z * rankValue P V μ hμ weighted α₀ (R₀ x) (seed x) z)| ≤
        2592 / (2:ℝ)^m * IntervalSums.mass w) :
    Decoding P s (emissionsAt P V) w (localProxy P V μ hμ weighted m M X₀ w)
      (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  have hr := projective E ho h
  have hd := local_diff P V K₀ R₀ hr.normal (hr.rank_shifts h hk) w μ hμ weighted seed hmk
  apply local_decoding E ho h hk μ hμ w p weighted hε hε' hn hμ' hs hM hprec hcase
  exact (abs_sub_le ..).trans ((add_le_add hscore hd).trans_eq (by ring))

theorem coded_decoding (hε : 0 < ε) (hε' : ε ≤ 1) (hn : 0 < n)
    (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hm : 0 < m)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hprec : 96192 ≤ (2:ℝ)^m * ε)
    (hb : SeedBounds P V μ hμ m M X₀ s w b)
    (hf : ∀ F : Fee n m, ∃ f : T → ℝ, ∀ x : Flow.Tree T, G.Accepted x → Witnessed D x →
      x.total f = Site.tally (R₀ x) D₁ M F)
    (hmk : (K₀).avg (search) ≤ 4 * (K₀).avg (fun x => (bill) (R₀ x)))
    (hscore : |eval s (codedProxy P V μ hμ m M X₀ w b) - (K₀).avg (sampled)| ≤
      2592 / (2:ℝ)^m * IntervalSums.mass w) :
    Decoding P s (emissionsAt P V) w (codedProxy P V μ hμ m M X₀ w b)
      (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  have ha (i : I) : α₀ i = ∑ z with (P.addr z).index = i, |w z| := by
    simp [Mixed.alpha,sum_filter]
  obtain ⟨hl,hc⟩ := transfer_seed E ho h μ hμ w b hb hf
  have hg := hmk.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hr := projective E ho h
  have he := physical_fee P V K₀ R₀ hr.normal (hr.rank_shifts h hk) w
  have hh := add_le_add (add_le_add he hl) hg
  rw [mass_total P w α₀ ha] at hh
  have hd : |(K₀).avg (sampled) - (K₀).avg (target)| ≤
      2562 / (2:ℝ)^m * IntervalSums.mass w := by
    rw [← Law.avg_sub]
    refine ((K₀).abs_avg_le _).trans (le_trans ?_ (hh.trans_eq (by unfold IntervalSums.mass; ring)))
    rw [← Law.avg_add,← Law.avg_add]
    exact (K₀).avg_mono fun j _ => physical_diff_le P V μ hμ α₀ b _ _ w ha hn hu hm
  apply (projective E ho h).physical_estimate h hk μ hμ h.word.some.val w _
    hε hε' hn hμ' hs hu hprec
  exact (abs_sub_le _ ((K₀).avg (sampled)) _).trans ((add_le_add hscore hd).trans_eq (by ring))

end
end IntervalSums.TurnRead.Physical.Build.Enlarged
