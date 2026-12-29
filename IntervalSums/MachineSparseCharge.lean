/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramVerified

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Using separate coordinate and norm weights in a projected law -/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z C U T : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}

local notation "Ω" => Legal (base P V k)

variable {G : System U T} {q : Projection G (base P V k)} {K : Law (Flow.Tree T)}

namespace Projective

variable [Fintype (Legal (base P V k))] {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ}
    (d : Projective s q K) (h : Admissible P V m B s) (hk : Full.cap m ≤ k)

include d h hk

variable [Fintype Z] [Nonempty I] [DecidableEq A] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) {p : Mixed.Exponent}

local notation "D₀" => heights P V μ hμ weighted
local notation "R₀" => projectedRanks q
local notation "indexAt" => fun z => (P.addr z).index

theorem anchorEstimate {ν : I → ℝ} (x₀ : Word n A) (w : Z → ℝ) (f : Ω → ℝ)
    (hε : 0 < ε) (hn : 0 < n) (hμ' : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1)
    (hM : 0 < M) (hprec : 96192 ≤ (2:ℝ)^m * ε)
    (hcase : AnchorCase D₀ ν p m M)
    (raw exactAt : Flow.Tree T → ℝ)
    (hraw : |eval s f - K.avg raw| ≤ 2754 / (2:ℝ)^m * IntervalSums.mass w)
    (hamb : K.Supports fun x =>
      |raw x - exactAt x| ≤ Ambiguity.expenses (R₀ x) D₀ P m M w)
    (hex : K.Supports fun x =>
      |(∑ z, w z * P.value (Program.word q x₀ x) z) - exactAt x| ≤
        Certification.expenses (R₀ x) D₀ P ε m M w) :
    Decoding P s (emissionsAt P V) w f (ε / 2 * Mixed.dual (indexAt) ν p w) := by
  rcases hcase with ⟨rfl,hc⟩|hx
  · exact d.estimate h hk μ hμ weighted x₀ w f hε hn hμ' hs hM hprec
      (hc.imp (fun a => ⟨EndpointMode.ordinary.inj a.1,a.2⟩)
        (fun a => ⟨EndpointMode.ordinary.inj a.1,a.2⟩)) raw exactAt hraw hamb hex
  let L := K.map R₀
  have he := Certification.penalty_avg D₀ L P d.normal (d.rank_shifts h hk) w
  rw [show L = K.map R₀ from rfl,Law.map_avg] at he
  let y (x : Flow.Tree T) := ∑ z, w z * P.value (Program.word q x₀ x) z
  let c := 3 * ε / 8 * IntervalSums.mass w
  have hb : |K.avg raw - K.avg y| ≤ (3 * ε / 8 + 54 / (2:ℝ)^m) * IntervalSums.mass w := by
    rw [← Law.avg_sub]
    refine (K.abs_avg_le _).trans ?_
    refine le_trans (b := K.avg (fun x => c +
      (3/2) * ((R₀ x).penalty P (D₀).levels w m / 9))) ?_ ?_
    · refine K.avg_mono fun i hi => ?_
      have hu := hamb i hi
      have hv := hex i hi
      dsimp only at hu hv
      rw [ExactAnchors.ambiguity_zero D₀ hx] at hu
      rw [Certification.expenses,ExactAnchors.lost_zero D₀ hx P w rfl,add_zero,abs_sub_comm] at hv
      refine (abs_sub_le (raw (K.draw i)) (exactAt (K.draw i)) (y (K.draw i))).trans ((add_le_add hu hv).trans_eq ?_)
      unfold c
      ring
    rw [Law.avg_add,Law.avg_const _ d.normal,Law.avg_scale]
    exact (add_le_add (le_refl c) (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 3/2))).trans_eq (by unfold c; ring)
  have ht := (abs_sub_le (eval s f) (K.avg raw) (K.avg y)).trans (add_le_add hraw hb)
  rw [← add_mul] at ht
  have hscale : 2754 / (2:ℝ)^m + (3 * ε / 8 + 54 / (2:ℝ)^m) ≤ ε / 2 := by
    field_simp
    nlinarith
  apply d.decoding x₀
  exact sub_le_iff_le_add'.mp (le_of_abs_le (ht.trans (mul_le_mul hscale
    (Mixed.mass_le_dual (indexAt) w hμ' hs p) (mass_nonneg _) (by positivity))))

end Projective
end
end IntervalSums.TurnRead.Physical.Build
