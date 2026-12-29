/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpret

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The first objective estimate for signed laws on legal derivations

The main table is not needed for this estimate. In the compressed
case a nonzero site column has a physical representative. This allows
us to recover its signed inequality without assuming a sign on any
individual derivation weight.
-/
namespace IntervalSums.TurnRead.Physical.Build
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

theorem codedSites (hp : Positive s (codedRows P V μ hμ m M R)) :
    Positive s (siteRecords m M E₁ R) := by
  intro j
  by_cases hj : ∃ ω, siteRecords m M E₁ R ω j ≠ 0
  · obtain ⟨ω,hj⟩ := hj
    obtain ⟨u,rfl⟩ := site_support E₁ R ω j hj
    exact hp (.inl u)
  push Not at hj
  simp [Signed.table,Signed.eval,hj]

def reported (ω : Ω) (z : Z) :=
  rawPayoff P V μ hμ weighted m M (R ω) z
    (rankSelection P V μ hμ weighted m M (R ω) z)

variable [Fintype Z] (w : Z → ℝ)

local notation "queryAt" => fun z => (P.addr z).index
local notation "α₀" => Mixed.alpha (queryAt) w

def localProxy (ω : Ω) :=
  (fresh).avg (fun b => ∑ z, w z * rankValue P V μ hμ weighted α₀ (R ω) b z)

def codedProxy (b : Site.CoverSeed n m) (ω : Ω) :=
  (fresh).avg (fun t => ∑ z, w z * codedValue P V μ hμ α₀ b (R ω) t z)

def SeedBounds (b : Site.CoverSeed n m) : Prop :=
  eval s (fun ω => ∑ G : Site n V.H m, if G.Realized (R ω)
    then G.codedLoss E₁ α₀ b M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α₀ ∧
  eval s (fun ω => ∑ G : Site n V.H m, G.codedBudget (R ω) E₁ α₀ b M) ≤
    516 / (2:ℝ)^m * Grid.total α₀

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

variable [Nonempty I] (p : Mixed.Exponent) (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (he : 96192 ≤ (2:ℝ)^m * ε)

local notation "allowance" => ε / 2 * Mixed.dual (queryAt) μ p w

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
    (h.trans (scale_error P μ m w p hμ' hs he (by norm_num) (by norm_num)))

theorem codedFirst (hp : Positive s (codedRows P V μ hμ m M R))
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    ∃ b : Site.CoverSeed n m, SeedBounds P V μ hμ m M R s w b ∧
      (∑ z, w z * Signed.table s (reported P V μ hμ false m M R) z) ≤
        eval s (codedProxy P V μ hμ m M R w b) + allowance := by
  obtain ⟨b,hl,hb,h⟩ := Incidence.coded m M P V R s ht μ hμ w α₀ (groups P w)
    (fun j => hp (.inr (.inr (.inr j)))) (fun j => hp (.inr (.inl j)))
    (codedSites P V μ hμ m M R s hp) (fun j => hp (.inr (.inr (.inl j)))) hn hu hm
  exact ⟨b,⟨hl,hb⟩,compare s w (fresh) _ (fun ω t => codedValue P V μ hμ α₀ b (R ω) t)
    (h.trans (scale_error P μ m w p hμ' hs he (by norm_num) (by norm_num)))⟩

end
end IntervalSums.TurnRead.Physical.Build
