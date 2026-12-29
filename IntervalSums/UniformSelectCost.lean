/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSelectError
public import IntervalSums.PacketSignedObservation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H : ℕ} {S A I Z Ω : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)

variable {m : ℕ} (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ)
    (s : Site.CoverSeed n m) (M : ℕ) (R : RankData n V.H) (z : Z) (b c : Bool)

local notation "D₀" => heights P V μ hμ false
local notation "endpt" => endpointCut P z b
local notation "sel" => rankSelection P V μ hμ false m M R z
local notation "coded" => codedSelection P V μ hμ α s M R z

local notation "cand" => candidateSite P V R m z b
local notation "h₀" => RankData.level P (Scale.levels P V) z

variable (G : Site n V.H m)
def siteFailure :=
  (∃ c, G.Candidate P V m z b c) ∧ G.codedMismatch D₀ α s M (endpt).val

variable [Fintype Z] (w : Z → ℝ)

def siteCost :=
  ∑ z, |w z| * ∑ b, if siteFailure P V μ hμ α s M z b G then 1 else 0

theorem site_cost_le (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|) :
    siteCost P V μ hμ α s M G w ≤ G.codedLoss D₀ α s M := by
  let f (i : I) (b : Bool) :=
    if (D₀).levels.height i = G.h.val ∧ G.codedMismatch D₀ α s M ((D₀).anchor (i,b))
    then (1:ℝ) else 0
  refine le_trans (b := ∑ z, ∑ b, |w z| * f (P.addr z).index b) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split
    · rename_i h
      obtain ⟨⟨c,hc⟩,hd⟩ := h
      have hh : (D₀).levels.height (P.addr z).index = G.h.val :=
        (congrArg Fin.val hc.1).symm
      have hu : (D₀).anchor ((P.addr z).index,b) = (endpointCut P z b).val := by cases b <;> rfl
      unfold f
      rw [hu,if_pos (And.intro hh hd)]
    exact ite_nonneg zero_le_one le_rfl

  rw [← sum_fiberwise univ (fun z => (P.addr z).index),Site.codedLoss,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  have he (z : Z) (hz : z ∈ univ.filter (fun z => (P.addr z).index = i)) :
      |w z| * f (P.addr z).index b = |w z| * f i b := by rw [(mem_filter.mp hz).2]
  rw [sum_congr rfl he,← sum_mul,← ha]
  simp only [f]
  split <;> simp [le_abs_self]

theorem candidate_total (hm : 0 < m) :
    (∑ z, |w z| * candidateCount P V μ hμ α s M R z) =
      ∑ G : Site n V.H m, if G.Realized R then siteCost P V μ hμ α s M G w else 0 := by
  simp only [candidateCount,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  by_cases hg : G.Realized R
  · rw [if_pos hg,siteCost]
    simp only [mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
    apply congrArg (|w z| * ·)
    exact if_congr (by simp only [candidateMismatch,siteFailure,
      candidate_iff P V R m z b,hg,hm,true_and]) rfl rfl
  rw [if_neg hg]
  simp only [candidateMismatch,candidate_iff P V R m,hg,false_and,exists_false,
    if_false,mul_zero,sum_const_zero]


variable [Fintype Ω] (X : Ω → RankData n V.H) (p : Ω → ℝ)

private theorem grouped {T : Type} [DecidableEq T] (key : Ω → T)
    (hp : ∀ j, 0 ≤ eval p (fun ω => if key ω = key j then 1 else 0))
    (f g : Ω → ℝ) (hle : ∀ i, f i ≤ g i)
    (he : ∀ i j, key i = key j → g i - f i = g j - f j) :
    eval p f ≤ eval p g := by
  rw [← sub_nonneg,eval,eval,← sum_sub_distrib,← sum_fiberwise_of_maps_to
    (t := univ.image key) (g := key) (fun i hi => mem_image_of_mem key hi)]
  refine sum_nonneg fun u hu => ?_
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  have h := hp j
  simp only [eval,mul_ite,mul_one,mul_zero,← sum_filter] at h
  apply le_trans (mul_nonneg h (sub_nonneg.mpr (hle j)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,he i j (mem_filter.mp hi).2]

local notation "choice" => candidates P V
set_option maxHeartbeats 600000 in
theorem signed_selection_le
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m)
    (ha : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|)
    (hp : ∀ G : Site n V.H m, 0 ≤ eval p (fun ω => G.flag (X ω)))
    (hk : ∀ z i, 0 ≤ eval p (fun ω =>
      if choice (X ω) m z = choice (X i) m z then 1 else 0)) :
    eval p (fun ω => ∑ z, |w z| * selectionLoss P V μ hμ α s M (X ω) z) ≤
      eval p (fun ω => ∑ G : Site n V.H m,
        if G.Realized (X ω) then G.codedLoss D₀ α s M else 0) := by
  have hs := Site.signed_site_mono X p hp (fun G => siteCost P V μ hμ α s M G w)
    (fun G => G.codedLoss D₀ α s M) (fun G _ _ => site_cost_le P V μ hμ α s M G w ha)
  apply le_trans _ hs
  simp_rw [← fun ω => candidate_total P V μ hμ α s M (X ω) w hm]
  have hw (f : Ω → Z → ℝ) :
      eval p (fun ω => ∑ z, |w z| * f ω z) =
        ∑ z, |w z| * eval p (fun ω => f ω z) := by
    simp only [eval,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun ω _ => mul_left_comm _ _ _
  rw [hw (fun ω z => selectionLoss P V μ hμ α s M (X ω) z),
    hw (fun ω z => candidateCount P V μ hμ α s M (X ω) z)]
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  apply grouped p (fun ω => candidates P V (X ω) m z) (hk z) _ _
    (fun ω => candidate_count_le P V μ hμ α s M (X ω) z hn hu)
  intro i j h
  rw [candidate_count_congr P V μ hμ α s M (X i) z h,
    candidate_loss_congr P V μ hμ α s M (X i) z hn hu h]

end
end IntervalSums.TurnRead.Physical.Direct
