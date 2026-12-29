/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalMarksMean
public import IntervalSums.GramLegalMarksPrice
public import IntervalSums.GramLegalTallyPlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Decoding with averaged mark searches

One way to state the remaining score comparison is against the same
proxy on the projected rank law. Then all mark searches can be averaged
out before decoding. In the compressed case a packet plan that stores
the adjacent widths supplies both endpoint fees.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

variable {n k m M : ℕ} {S A I Z C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [DecidableEq (Choice P V k)]
    [Fintype Z] [Nonempty I] [DecidableEq A] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} {B : C → Test (Choice P V k)}
    {s : Legal (base P V k) → ℝ} (h : Admissible P V m B s) (w : Z → ℝ)
    (b : Site.CoverSeed n m) {p : Mixed.Exponent}

local notation "trees" => fun ω : Legal (base P V k) => ω.val
local notation "X₀" => legalRanks (k := k) P V
local notation "D₀" => heights P V μ hμ false
local notation "indexAt" => fun z => (P.addr z).index
local notation "α₀" => Mixed.alpha (indexAt) w
local notation "mode" => EndpointMode.coded (Site.rule D₀ α₀ b)

section Ordinary

variable (L : PacketPlan (k := k) P V μ hμ weighted hn m M)
local notation "layout" =>
  (legalInstall P V μ hμ weighted hn m M L.verify L.search).catalogue.layout trees

omit [Nonempty I] [DecidableEq A] in
theorem LocalPayment.of_mean
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hk : Full.cap m ≤ k)
    (hscore : |eval s (localProxy P V μ hμ weighted m M X₀ w) -
      (feasible L.edges ho h).law.avg (localProxy P V μ hμ weighted m M (projectedRanks L.proj) w)| ≤
        2592 / (2:ℝ)^m * IntervalSums.mass w) :
    LocalPayment h w L ho := by
  have hr := projective L.edges ho h
  have hd := local_mean_diff P V μ hμ weighted m M (feasible L.edges ho h).law
    (projectedRanks L.proj) w hr.normal (hr.rank_shifts h hk)
  exact (abs_sub_le ..).trans ((add_le_add hscore hd).trans_eq (by ring))

end Ordinary

section Compressed

variable (L : PacketPlan (k := k) P V μ hμ
    (.coded (Site.rule (heights P V μ hμ false) (Mixed.alpha (fun z => (P.addr z).index) w) b)) hn m M)
local notation "layout" => (legalInstall P V μ hμ mode hn m M L.verify L.search).catalogue.layout trees
local notation "R₀" => projectedRanks L.proj
local notation "D₁" => heights P V μ hμ mode

omit [Nonempty I] [DecidableEq A] in
theorem CodedPayment.of_fresh_widths
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hk : Full.cap m ≤ k) (hw : L.HasWidths) (seed : Flow.Tree L.T → PhysicalSeeds m M)
    (hf : MarkPool.Fresh (feasible L.edges ho h).law R₀ seed D₁)
    (hscore : |eval s (codedProxy P V μ hμ m M X₀ w b) -
      (feasible L.edges ho h).law.avg (fun x => ∑ z, w z * codedValue P V μ hμ α₀ b (R₀ x) (seed x) z)| ≤
        2592 / (2:ℝ)^m * IntervalSums.mass w) :
    CodedPayment h w b L ho :=
  CodedPayment.of_fresh h w b L ho seed (L.additive hk hw) hf hscore

theorem coded_mean_decoding
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hk : Full.cap m ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1) (hμ' : ∀ i, 0 < μ i)
    (hs : ∑ i, μ i = 1) (hm : 0 < m) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (hprec : 96192 ≤ (2:ℝ)^m * ε) (hb : SeedBounds P V μ hμ m M X₀ s w b)
    (hw : L.HasWidths)
    (hscore : |eval s (codedProxy P V μ hμ m M X₀ w b) -
      (feasible L.edges ho h).law.avg (codedProxy P V μ hμ m M R₀ w b)| ≤
        2592 / (2:ℝ)^m * IntervalSums.mass w) :
    Decoding P s (emissionsAt P V) w (codedProxy P V μ hμ m M X₀ w b)
      (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  have hr := projective L.edges ho h
  obtain ⟨hl,hc⟩ := transfer_seed L.edges ho h μ hμ w b hb (L.additive hk hw)
  have hd := coded_mean_diff P V μ hμ m M (feasible L.edges ho h).law
    R₀ w b hr.normal (hr.rank_shifts h hk) hn hu hm hl hc
  apply hr.physical_estimate h hk μ hμ h.word.some.val w _ hε hε' hn hμ' hs hu hprec
  exact (abs_sub_le ..).trans ((add_le_add hscore hd).trans_eq (by ring))

end Compressed
end
end IntervalSums.TurnRead.Physical.Build.Closed
