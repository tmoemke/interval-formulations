/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSitesSum
public import IntervalSums.GramInterpretMarks
public import IntervalSums.UniformRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Fresh mark searches over arbitrary rank laws

The rank sampler may be any finite law, including a projection of
enlarged derivations. In this file the seed is drawn separately after
the ranks. The bounds also give one constant seed attaining the mark
estimate. No statement about the score at that constant seed is needed.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Signed Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option quotPrecheck false

noncomputable section

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]

private theorem records_nonneg (m M : ℕ) (D : Heights n I H) (K : Law Ω)
    (R : Ω → RankData n H) :
    Positive K.weight (siteRecords m M D (fun j => R (K.draw j))) :=
  fun _ => sum_nonneg fun j _ => mul_nonneg (K.nonneg j) (siteRecords_nonneg ..)

private theorem choose_seed {U : Type} [Fintype U] [Nonempty U] (f : U → ℝ) :
    ∃ t, f t ≤ (Law.uniform U).avg f := by
  obtain ⟨t,_,ht⟩ := exists_min_image univ f univ_nonempty
  refine ⟨t,?_⟩
  exact ((Law.uniform U).avg_const (Law.uniform_normal _) (f t)).symm.trans_le
    ((Law.uniform U).avg_mono fun j _ => ht _ (mem_univ _))

variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    (K : Law Ω) (R : Ω → RankData n V.H) [Fintype Z] (w : Z → ℝ) (b : Site.CoverSeed n m)

local notation "α₀" => Mixed.alpha (fun z => Address.index (P.addr z)) w
local notation "D₀" => heights P V μ hμ false
local notation "D" => heights P V μ hμ weighted
local notation "fresh" => Law.uniform (PhysicalSeeds m M)
local notation "bill" => fun x => ∑ G : Site n V.H m, G.codedBudget (R x) D₀ α₀ b M
local notation "plain" => fun x => ∑ G : Site n V.H m, G.budget (R x) D M α₀

omit [Fintype I] in
private theorem mark_groups (i : I) : α₀ i = ∑ z with (P.addr z).index = i, |w z| := by
  simp [Mixed.alpha,sum_filter]

theorem local_marks_avg :
    K.avg (fun x => (fresh).avg fun t => searches P V R w μ hμ weighted (fun _ => t) x) ≤
      4 * K.avg (plain) :=
  charges_bound P V μ hμ weighted M (fun j => R (K.draw j)) α₀ w K.weight
    (records_nonneg m M D K R) (mark_groups P w)

theorem coded_marks_avg :
    K.avg (fun x => (fresh).avg fun t => markCharges P V μ hμ α₀ b (R x) t w) ≤
      4 * K.avg (bill) := by
  let X := fun j => R (K.draw j)
  refine le_trans ?_ (coded_charges_bound P V μ hμ M α₀ b w X K.weight
    (records_nonneg m M D₀ K R) (mark_groups P w))
  apply le_of_eq
  change _ = K.avg (fun x => (fresh).avg fun seed => ∑ G : Site n V.H m,
    ∑ z, |w z| * ∑ a, codedChargeAt P V μ hμ M G (R x) z a α₀ b seed)
  apply K.avg_congr
  intro j _
  apply (fresh).avg_congr
  intro l _
  unfold markCharges
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Site n V.H m))) (t := (univ : Finset Z))]
  exact sum_congr rfl fun z _ => sum_comm

theorem local_marks_seed :
    ∃ t : PhysicalSeeds m M, K.avg (searches P V R w μ hμ weighted (fun _ => t)) ≤
      4 * K.avg (plain) := by
  have h := local_marks_avg P V μ hμ weighted m M K R w
  rw [Law.avg_comm] at h
  obtain ⟨t,ht⟩ := choose_seed (fun t : PhysicalSeeds m M =>
    K.avg (searches P V R w μ hμ weighted (fun _ => t)))
  exact ⟨t,ht.trans h⟩

theorem coded_marks_seed :
    ∃ t : PhysicalSeeds m M, K.avg (fun x => markCharges P V μ hμ α₀ b (R x) t w) ≤
      4 * K.avg (bill) := by
  have h := coded_marks_avg P V μ hμ m M K R w b
  rw [Law.avg_comm] at h
  obtain ⟨t,ht⟩ := choose_seed (fun t : PhysicalSeeds m M =>
    K.avg (fun x => markCharges P V μ hμ α₀ b (R x) t w))
  exact ⟨t,ht.trans h⟩

end
end IntervalSums.TurnRead.Physical.Build
