/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSparseCharge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Decoding signed projections with distinct coordinate weights -/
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

include hk
variable [Nonempty I] [DecidableEq A] (p : Mixed.Exponent) {ν : I → ℝ}

theorem anchor_decoding (weighted : Bool) (hε : 0 < ε) (hε' : ε ≤ 1) (hn : 0 < n)
    (hμ' : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1) (hM : 0 < M)
    (hprec : 96192 ≤ (2:ℝ)^m * ε)
    (hcase : AnchorCase (heights P V μ hμ weighted) ν p m M)
    (hscore : |eval s (localProxy P V μ hμ weighted m M X₀ w) -
        (K₀).avg (fun x => rawTotal P V μ hμ weighted m M (R₀ x) w)| ≤
        2754 / (2:ℝ)^m * IntervalSums.mass w) :
    Decoding P s (emissionsAt P V) w (localProxy P V μ hμ weighted m M X₀ w)
      (ε / 2 * Mixed.dual (indexAt) ν p w) := by
  let x₀ := h.word.some.val
  refine (projective E ho h).anchorEstimate h hk μ hμ weighted x₀ w _
    hε hn hμ' hs hM hprec hcase _
    (fun x => exactTotal P V μ hμ weighted m M (R₀ x) w) hscore
    (fun _ _ => rawTotal_error P V μ hμ weighted m M _ w) ?_
  intro j hj
  let R := R₀ ((K₀).draw j)
  refine (abs_sub_le _ (∑ z, w z * R.checked P (Scale.levels P V) z) _).trans ?_
  rw [Certification.expenses,add_assoc]
  exact add_le_add (projected_checked q x₀ ((feasible E ho h).supports j hj) hε hε' w)
    (exactTotal_error P V μ hμ weighted m M R w)

end
end IntervalSums.TurnRead.Physical.Build.Enlarged
