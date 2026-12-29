/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSelectSite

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

theorem candidate_serving (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) :
    sel b = some c ↔
      ∃ G, cand c = some G ∧ G.lo.val ≤ (endpt).val ∧ (endpt).val ≤ G.hi.val := by
  constructor
  · intro h
    obtain ⟨_,hd⟩ := selected_serving P V μ hμ false M R z b (m := m) (by simp [h])
    exact ⟨_,selected_candidate P V μ hμ M R z b c h,hd.2.2.2.1⟩
  rintro ⟨G,hg,hc⟩
  obtain ⟨hr,hm,hh,hdir,hv⟩ := (candidate_iff P V R m z b c).mp hg
  have hd : delivered P V μ hμ false M G z b := by
    refine ⟨hm,hh,?_,hc,hv,?_⟩
    · cases c
      · exact Or.inl hdir
      exact Or.inr hdir
    rw [← hh]
    exact ⟨_,rfl,(G.ordinary_certified R D₀ M hr rfl hn hu hm _).mpr hc⟩
  obtain ⟨ha,rfl⟩ := serving_selected P V μ hμ false M G R z b hr hd
  obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp ha
  change route sel b = candidateDir b c at hdir
  rw [ht]
  cases t <;> cases c <;> simp [route,ht,candidateDir] at hdir ⊢


theorem candidate_rank_congr {T : RankData n V.H}
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (ht : candidates P V R m z = candidates P V T m z) :
    sel = rankSelection P V μ hμ false m M T z := by
  funext u
  have he (v : Bool) : sel u = some v ↔ rankSelection P V μ hμ false m M T z u = some v := by
    rw [candidate_serving P V μ hμ M R z u v hn hu,
      candidate_serving P V μ hμ M T z u v hn hu]
    unfold candidates at ht
    rw [ht]
  cases hs : sel u with
  | none =>
    cases hg : rankSelection P V μ hμ false m M T z u with
    | none => rfl
    | some v => exact hs.symm.trans ((he v).mpr hg)
  | some v => exact ((he v).mp hs).symm

theorem candidate_coded_congr {T : RankData n V.H}
    (ht : candidates P V R m z = candidates P V T m z) :
    coded = codedSelection P V μ hμ α s M T z := by
  funext u
  unfold candidates at ht
  unfold codedSelection
  rw [ht]

theorem candidate_loss_congr {T : RankData n V.H}
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (ht : candidates P V R m z = candidates P V T m z) :
    selectionLoss P V μ hμ α s M R z = selectionLoss P V μ hμ α s M T z := by
  unfold selectionLoss
  rw [candidate_coded_congr P V μ hμ α s M R z ht,candidate_rank_congr P V μ hμ M R z hn hu ht]


def candidateMismatch (G : Site n V.H m) :=
  (∃ c, candidateSite P V R m z b c = some G) ∧ G.codedMismatch D₀ α s M (endpt).val

theorem candidate_admitted_iff (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (ht : ∀ G, ¬ candidateMismatch P V μ hμ α s M R z b G) :
    codedAdmits P V μ hμ α s M z b (cand c) ↔ sel b = some c := by
  rw [candidate_serving P V μ hμ M R z b c hn hu]
  have he (G : Site n V.H m) (hg : cand c = some G) :
      Anchor.Certified ((D₀).T G.h.val) (G.codedCells D₀ α s M).1
      (G.codedCells D₀ α s M).2 (endpt).val ↔
      G.lo.val ≤ (endpt).val ∧ (endpt).val ≤ G.hi.val :=
    of_not_not fun h => ht G ⟨⟨c,hg⟩,h⟩
  exact exists_congr fun G => and_congr_right (he G)

theorem candidate_no_error (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (ht : ∀ b G, ¬ candidateMismatch P V μ hμ α s M R z b G) :
    coded = sel := by
  funext u
  unfold codedSelection
  simp only [candidate_admitted_iff P V μ hμ α s M R z u _ hn hu (ht u)]
  rcases sel u with _|(_|_) <;> simp

def candidateCount : ℝ :=
  ∑ G : Site n V.H m, ∑ b, if candidateMismatch P V μ hμ α s M R z b G then 1 else 0

theorem candidate_count_congr {T : RankData n V.H}
    (ht : candidates P V R m z = candidates P V T m z) :
    candidateCount P V μ hμ α s M R z = candidateCount P V μ hμ α s M T z := by
  unfold candidates at ht
  apply sum_congr rfl
  intro G _
  apply sum_congr rfl
  intro v _
  exact if_congr (by unfold candidateMismatch; rw [ht]) rfl rfl

theorem candidate_count_le (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) :
    selectionLoss P V μ hμ α s M R z ≤ candidateCount P V μ hμ α s M R z := by
  unfold selectionLoss candidateCount
  split
  · exact sum_nonneg fun G _ => sum_nonneg fun b _ => ite_nonneg zero_le_one le_rfl
  · rename_i h
    have hh := mt (candidate_no_error P V μ hμ α s M R z hn hu) h
    push Not at hh
    obtain ⟨v,G,hg⟩ := hh
    apply le_trans _ (single_le_sum (fun _ _ =>
      sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ G))
    apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ v))
    rw [if_pos hg]

end
end IntervalSums.TurnRead.Physical.Direct
