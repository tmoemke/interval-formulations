/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSelect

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

section Candidate
variable (R : RankData n V.H) (m : ℕ) (z : Z) (b c : Bool)
    {G : Site n V.H m}

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "k₀" => PatternRoles.lookup V.H m h₀ (Turns.memory _ j₀) b
local notation "i₀" => candidateIndex j₀ b c

structure CandidateSpec (G : Site n V.H m) : Prop where
  realized : G.Realized R
  src : G.src R = i₀
  dst : G.dst R = j₀
  dir : G.dir = candidateDir b c
  d : G.d = if c then k₀ else PatternRoles.singleton m
  height : G.h.val = h₀
  depth : G.d.val / 2 < m

private theorem option_if {X : Type} {q : Prop} [Decidable q] {x y : X} :
    (if q then some x else none) = some y ↔ q ∧ x = y := by
  by_cases h : q <;> simp [h]

theorem candidate_spec (he : candidateSite P V R m z b c = some G) :
    CandidateSpec P V R m z b c G := by
  unfold candidateSite at he
  dsimp only at he
  obtain ⟨⟨hi,hd,hc⟩,rfl⟩ := option_if.mp he
  ·

    have hu : R.index h₀ (ends R h₀ i₀).1 = i₀ :=
      (R.mem_block hi _).mp ⟨le_rfl,(R.block _ _).nonempty⟩
    have hv : R.index h₀ (ends R h₀ j₀).1 = j₀ :=
      (R.mem_block (R.index_mem _ _) _).mp ⟨le_rfl,(R.block _ _).nonempty⟩
    refine ⟨?_,hu,hv,rfl,rfl,rfl,hd⟩
    dsimp only [Site.Realized,Site.src,Site.dst]
    rw [hu,hv]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    cases c with
    | false => exact ⟨rfl,rfl⟩
    | true => exact ⟨(hc rfl).1,hd,(hc rfl).2,rfl⟩
def Site.Candidate (G : Site n V.H m) :=
  G.h = levelFin P V z ∧ G.dir = candidateDir b c ∧
  G.left.val ≤ (P.addr z).cut.val ∧ (P.addr z).cut.val ≤ G.right.val

theorem candidate_iff :
    candidateSite P V R m z b c = some G ↔
      G.Realized R ∧ 0 < m ∧ G.Candidate P V m z b c := by
  constructor
  · intro h
    have hs := candidate_spec P V R m z b c h
    refine ⟨hs.realized,lt_of_le_of_lt (Nat.zero_le _) hs.depth,
      Fin.ext hs.height,hs.dir,?_⟩
    have ht := hs.realized
    rw [← ht.2.2.1,← ht.2.2.2.1,hs.height,hs.dst]
    exact (R.mem_block (R.index_mem _ _) _).mpr rfl

  rintro ⟨hg,hm,hh,hdir,hv⟩
  have hh' : G.h.val = h₀ := congrArg Fin.val hh
  have hd := G.cover_depth R hg hm
  obtain ⟨hl,hu,hl',hu',ha⟩ := hg
  rw [← hl',← hu'] at hv
  have hj : G.dst R = j₀ := by
    have e := (R.mem_block (R.index_mem G.h.val G.left) (P.addr z).cut).mp hv
    rw [hh'] at e
    simpa only [Site.dst,hh'] using e.symm
  have hc : G.src R = i₀ ∧ G.d = (if c then k₀ else PatternRoles.singleton m) ∧
      (c = true → 0 < G.d.val ∧ (if b then j₀+1 = i₀ else i₀+1 = j₀)) := by
    rw [hdir,hj,hh'] at ha
    cases c with
    | false => exact ⟨ha.2,ha.1,by simp⟩
    | true =>
      have he : G.src R = candidateIndex j₀ b true := by
        have h := ha.2.2.1
        cases b <;> simp [candidateIndex] at h ⊢ <;> omega
      exact ⟨he,ha.2.2.2,fun _ => ⟨ha.1,he ▸ ha.2.2.1⟩⟩
  obtain ⟨hi,hk,ha⟩ := hc
  have him : i₀ ∈ R.occupied h₀ := by
    rw [← hi,← hh']
    exact R.index_mem G.h.val G.lo
  rw [hh',hi] at hl hu
  rw [hh',hj] at hl' hu'
  unfold candidateSite
  dsimp only
  apply option_if.mpr
  rw [← hk]
  exact ⟨⟨him,hd,ha⟩,Site.ext hh.symm hdir.symm rfl
    (Fin.ext hl) (Fin.ext hu) (Fin.ext hl') (Fin.ext hu')⟩

end Candidate

variable {m : ℕ} (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ)
    (s : Site.CoverSeed n m) (M : ℕ) (R : RankData n V.H) (z : Z) (b c : Bool)

local notation "D₀" => heights P V μ hμ false
local notation "endpt" => endpointCut P z b
local notation "sel" => rankSelection P V μ hμ false m M R z
local notation "coded" => codedSelection P V μ hμ α s M R z

theorem coded_selected (h : coded b = some c) :
    codedAdmits P V μ hμ α s M z b (candidateSite P V R m z b c) := by
  unfold codedSelection at h
  split at h
  · cases Option.some.inj h
    assumption
  split at h
  · cases Option.some.inj h
    assumption
  contradiction

theorem selected_candidate (h : sel b = some c) :
    candidateSite P V R m z b c =
      some (selectedSite P V μ hμ false M R z b (m := m)) := by
  obtain ⟨hg,hd⟩ := selected_serving P V μ hμ false M R z b (m := m) (by simp [h])
  refine (candidate_iff P V R m z b c).mpr
    ⟨hg,hd.1,hd.2.1,?_,hd.2.2.2.2.1⟩
  change route sel b = candidateDir b c
  simp only [route,h,candidateDir,Option.some.injEq]

theorem selected_admitted (h : sel = coded) (hn : sel b ≠ none) :
    let G := selectedSite P V μ hμ false M R z b (m := m)
    Anchor.Certified ((D₀).T G.h.val) (G.codedCells D₀ α s M).1
      (G.codedCells D₀ α s M).2 (endpt).val := by
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨G,hg,ht⟩ := coded_selected P V μ hμ α s M R z b c (h ▸ hc)
  have he := selected_candidate P V μ hμ M R z b c hc
  rw [hg] at he
  cases Option.some.inj he
  exact ht

end
end IntervalSums.TurnRead.Physical.Direct
