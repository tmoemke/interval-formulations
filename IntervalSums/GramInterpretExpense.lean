/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretTally
public import IntervalSums.UniformRankError
public import IntervalSums.PacketExactMixed
public import IntervalSums.PacketAmbiguityMean
public import IntervalSums.TurnPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The second error budget for a law projected onto arbitrary legal trees

The only distributional condition for paying the exact and ambiguity
expenses is the shift constraint. After transporting it through the
projection, the two remaining pointwise inequalities are required only
on the positive support of the enlarged law.
-/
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

theorem rank_shifts : Certification.Shifts (K.map (projectedRanks q)) m := by
  intro l hl t b j hj
  have he := d.shifts h hk t l (Nat.le_succ_of_le hl) b j hj
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ => ?_
  rcases (K.nonneg i).eq_or_lt with hz|hi
  · simp [Law.map,← hz]
  simp only [Law.map, projectedRanks, dif_pos (q.accepted (d.support i hi))]
  all_goals rfl

variable [Fintype Z] [Nonempty I] [DecidableEq A] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) {p : Mixed.Exponent}

local notation "D₀" => heights P V μ hμ weighted
local notation "R₀" => projectedRanks q
local notation "indexAt" => fun z => (P.addr z).index

theorem estimate (x₀ : Word n A) (w : Z → ℝ) (f : Ω → ℝ)
    (hε : 0 < ε) (hn : 0 < n) (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hM : 0 < M) (hprec : 96192 ≤ (2:ℝ)^m * ε)
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))
    (raw exactAt : Flow.Tree T → ℝ)
    (hraw : |eval s f - K.avg raw| ≤ 2754 / (2:ℝ)^m * IntervalSums.mass w)
    (hamb : K.Supports fun x =>
      |raw x - exactAt x| ≤ Ambiguity.expenses (R₀ x) D₀ P m M w)
    (hex : K.Supports fun x =>
      |(∑ z, w z * P.value (Program.word q x₀ x) z) - exactAt x| ≤
        Certification.expenses (R₀ x) D₀ P ε m M w) :
    Decoding P s (emissionsAt P V) w f (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  let L := K.map R₀
  have shifts : Certification.Shifts L m := d.rank_shifts h hk
  have hc : ((D₀).weighted = true ∧ Anchor.AtMost M p) ∨
      ((D₀).weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M) :=
    hcase.imp (fun a => ⟨congrArg EndpointMode.ordinary a.1,a.2⟩)
      (fun a => ⟨congrArg EndpointMode.ordinary a.1,a.2⟩)
  have he := Certification.expenses_avg D₀ L P hε hn rfl hμ' hs d.normal shifts hM hc w
  have hb := Ambiguity.expenses_avg D₀ L P hn hμ' hs d.normal shifts hM hc w
  rw [show L = K.map R₀ from rfl,Law.map_avg] at he hb
  let y (x : Flow.Tree T) := ∑ z, w z * P.value (Program.word q x₀ x) z
  have he' : |K.avg y - K.avg exactAt| ≤
      (3 * ε / 8 + 6180 / (2:ℝ)^m) * Mixed.dual (indexAt) μ p w := by
    rw [← Law.avg_sub]
    refine (K.abs_avg_le _).trans (le_trans ?_ he)
    exact K.avg_mono hex
  have hb' : |K.avg raw - K.avg exactAt| ≤
      3090 / (2:ℝ)^m * Mixed.dual (indexAt) μ p w := by
    rw [← Law.avg_sub]
    refine (K.abs_avg_le _).trans (le_trans ?_ hb)
    exact K.avg_mono hamb
  have hm := Mixed.mass_le_dual (indexAt) w hμ' hs p
  have hr := hraw.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [abs_sub_comm] at he'
  have ht : |eval s f - K.avg y| ≤
      (3 * ε / 8 + 12024 / (2:ℝ)^m) * Mixed.dual (indexAt) μ p w := by
    refine (abs_sub_le _ (K.avg raw) _).trans ?_
    have hi := (abs_sub_le _ (K.avg exactAt) _).trans (add_le_add hb' he')
    exact (add_le_add hr hi).trans_eq (by ring)
  have hscale : 3 * ε / 8 + 12024 / (2:ℝ)^m ≤ ε / 2 := by
    field_simp
    nlinarith
  apply d.decoding x₀
  exact sub_le_iff_le_add'.mp (le_of_abs_le (ht.trans (mul_le_mul_of_nonneg_right
    hscale (Mixed.dual_nonneg (indexAt) hμ' p w))))

/-- At physical resolution both the mask error and the ambiguity
can be paid directly from the decoded ranks. Only the comparison of
the proxy to the physical raw score remains. -/
theorem physical_estimate (x₀ : Word n A) (w : Z → ℝ) (f : Ω → ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hn : 0 < n) (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hprec : 96192 ≤ (2:ℝ)^m * ε)
    (hraw : |eval s f - K.avg (fun x => ∑ z, w z * rawPayoff P V μ hμ false m M (R₀ x) z
      (rankSelection P V μ hμ false m M (R₀ x) z))| ≤ 5154 / (2:ℝ)^m * IntervalSums.mass w) :
    Decoding P s (emissionsAt P V) w f (ε / 2 * Mixed.dual (indexAt) μ p w) := by
  let L := K.map R₀
  let raw (x : Flow.Tree T) := ∑ z, w z * rawPayoff P V μ hμ false m M (R₀ x) z
    (rankSelection P V μ hμ false m M (R₀ x) z)
  let y (x : Flow.Tree T) := ∑ z, w z * P.value (Program.word q x₀ x) z
  have he := Certification.penalty_avg (heights P V μ hμ false) L P
    d.normal (d.rank_shifts h hk) w
  rw [show L = K.map R₀ from rfl,Law.map_avg] at he
  have hb : |K.avg raw - K.avg y| ≤
      (3 * ε / 8 + 36 / (2:ℝ)^m) * IntervalSums.mass w := by
    rw [abs_sub_comm,← Law.avg_sub,add_mul]
    refine (K.abs_avg_le _).trans ?_
    have hc := K.avg_const d.normal (3 * ε / 8 * IntervalSums.mass w)
    refine le_trans ?_ (add_le_add hc.le he)
    rw [← Law.avg_add]
    refine K.avg_mono fun j hj => ?_
    let R := R₀ (K.draw j)
    exact (abs_sub_le _ (∑ z, w z * R.checked P (Scale.levels P V) z) _).trans
      (add_le_add (projected_checked q x₀ (d.support j hj) hε hε' w)
        (physical_check_weighted P V μ hμ R hn hu w))
  have ht := (abs_sub_le (eval s f) (K.avg raw) (K.avg y)).trans (add_le_add hraw hb)
  rw [← add_mul] at ht
  have hscale : 5154 / (2:ℝ)^m + (3 * ε / 8 + 36 / (2:ℝ)^m) ≤ ε / 2 := by
    field_simp
    nlinarith
  apply d.decoding x₀
  exact sub_le_iff_le_add'.mp (le_of_abs_le (ht.trans (mul_le_mul hscale
    (Mixed.mass_le_dual (indexAt) w hμ' hs p) (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))))

end Projective

end
end IntervalSums.TurnRead.Physical.Build
