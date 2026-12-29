/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramVerified

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Projecting the signed auxiliary inequalities at the requested norm -/
namespace IntervalSums.TurnRead.Physical.Build.AnchorProof
open Classical Finset Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option quotPrecheck false

noncomputable section

variable {n : ℕ} {S A I Z Ω : Type} [Fintype I] [Fintype Ω] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    (R : Ω → RankData n V.H) (s : Ω → ℝ) (ht : ∑ ω, s ω = 1)

local notation "E₁" => heights P V μ hμ false
local notation "fresh" => Law.uniform (PhysicalSeeds m M)

variable [Fintype Z] (w : Z → ℝ)

local notation "queryAt" => fun z => (P.addr z).index
local notation "α₀" => Mixed.alpha (queryAt) w

omit [Fintype I] [Fintype Ω] in
private theorem groups (i : I) : α₀ i = ∑ z with (P.addr z).index = i, |w z| := by
  simp [Mixed.alpha,sum_filter]

private theorem compare {U : Type} (L : Law U) (x : Ω → Z → ℝ) (y : Ω → U → Z → ℝ)
    {a : ℝ} (h : eval s (fun ω => ∑ z, w z * (x ω z - L.avg (fun b => y ω b z))) ≤ a) :
    (∑ z, w z * Signed.table s x z) ≤
      eval s (fun ω => L.avg fun b => ∑ z, w z * y ω b z) + a := by
  have hw (ω : Ω) := Law.avg_weighted_sum L univ w (fun z b => y ω b z)
  simp_rw [hw]
  rw [← sub_le_iff_le_add']
  have eq : (∑ z, w z * Signed.table s x z) = eval s (fun ω => ∑ z, w z * x ω z) := by
    simp only [Signed.table,Signed.eval,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq]
  simpa only [Signed.eval,mul_sub,sum_sub_distrib] using h

variable [Nonempty I] (ν : I → ℝ) (p : Mixed.Exponent) (hμ' : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1)
    (he : 96192 ≤ (2:ℝ)^m * ε)

local notation "allowance" => ε / 2 * Mixed.dual (queryAt) ν p w

include hμ' hs he in
private theorem scale_error {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 2562) :
    c / (2:ℝ)^m * IntervalSums.mass w ≤ allowance := by
  have hd : c / (2:ℝ)^m ≤ ε / 2 := by
    field_simp
    nlinarith
  exact mul_le_mul hd (Mixed.mass_le_dual (queryAt) w hμ' hs p)
    (sum_nonneg fun _ _ => abs_nonneg _) ((by positivity : 0 ≤ c / (2:ℝ)^m).trans hd)

include ht hμ' hs he

theorem localFirst (hp : Positive s (localRows P V μ hμ weighted m M R)) :
    (∑ z, w z * Signed.table s (reported P V μ hμ weighted m M R) z) ≤
      eval s (localProxy P V μ hμ weighted m M R w) + allowance := by
  have h := Incidence.standard m M P V R s ht μ hμ w α₀ (groups P w) weighted
    (fun j => hp (.inr (.inr j))) (fun j => hp (.inr (.inl j))) (fun j => hp (.inl j))
  exact compare s w (fresh) _ (fun ω b => rankValue P V μ hμ weighted α₀ (R ω) b)
    (h.trans (scale_error P m w ν p hμ' hs he (by norm_num) (by norm_num)))

end
end IntervalSums.TurnRead.Physical.Build.AnchorProof
