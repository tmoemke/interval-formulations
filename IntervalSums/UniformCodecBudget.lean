/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCodecLoss
public import IntervalSums.PacketSignedMean

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed budgets for the coded endpoint policy

At full physical precision, ordinary certification agrees exactly with
source membership. Any mass gained by coding the endpoints is therefore
paid for by the coded loss. In a signed representation this inequality
is applied after grouping by site, whose total coefficient is nonnegative.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]

namespace Site
variable (G : Site n H m) (R : RankData n H) (D : Heights n I H)
    (α : I → ℝ) (s : CoverSeed n m) (M : ℕ)

def codedCells :=
  (EndpointMode.coded (rule D α s)).bounds M G.h.val (G.view D M)

def codedPolicy := D.policy G.h.val α G.dir (some (G.codedCells D α s M))

def codedBudget :=
  if G.Realized R then Grid.total (G.codedPolicy D α s M).α / (2:ℝ)^(m-G.d.val/2) else 0

theorem ordinary_certified (hg : G.Realized R) (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) (t : ℕ) :
    Anchor.Certified (D.T G.h.val) (G.cells D M).1 (G.cells D M).2 t ↔
      G.lo.val ≤ t ∧ t ≤ G.hi.val := by
  have ht : ∀ t, D.T G.h.val t = t := by intro; simp [Heights.T,hw]
  have hd := G.cover_depth R hg hm
  obtain ⟨hl,hr⟩ := G.visible D M R hg ht hn hu hd
  have he : (G.view D M).first.width = 1 := (G.mesh_fit D M R hg ht hn hu hd).1
  simp only [Anchor.Certified,cells,hl,hr,he,ht,Nat.cast_succ t,add_le_add_iff_right,
    Nat.cast_le,Nat.cast_lt,Nat.lt_succ_iff]

theorem coded_mass_le (hg : G.Realized R) (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    Grid.total (G.codedPolicy D α s M).α ≤
      Grid.total (G.policy D M α).α + G.codedLoss D α s M := by
  change (∑ j : I × Bool, |(G.codedPolicy D α s M).α j|) ≤
    (∑ j : I × Bool, |(G.policy D M α).α j|) + G.codedLoss D α s M
  rw [codedLoss,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold codedPolicy policy
  simp only [Heights.policy_weight,Heights.certifiedWeight]
  split
  · rename_i h
    obtain ⟨hl,hd,hc⟩ := h
    change Anchor.Certified (D.T G.h.val) (G.codedCells D α s M).1
      (G.codedCells D α s M).2 (D.anchor j) at hc
    by_cases ht : G.lo.val ≤ D.anchor j ∧ D.anchor j ≤ G.hi.val
    · have he : D.eligibleAt G.h.val (D.T G.h.val) G.dir (some (G.cells D M)) j :=
        ⟨hl,hd,(G.ordinary_certified R D M hg hw hn hu hm _).mpr ht⟩
      rw [if_pos he]
      exact le_add_of_nonneg_right (ite_nonneg (abs_nonneg _) le_rfl)
    have he : G.codedMismatch D α s M (D.anchor j) := fun h => ht (h.mp hc)
    rw [if_pos (And.intro hl he)]
    exact le_add_of_nonneg_left (abs_nonneg _)
  rw [abs_zero]
  exact add_nonneg (abs_nonneg _) (ite_nonneg (abs_nonneg _) le_rfl)

theorem codedBudget_le (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    G.codedBudget R D α s M ≤ G.budget R D M α +
      (if G.Realized R then G.codedLoss D α s M else 0) := by
  by_cases hg : G.Realized R
  · rw [codedBudget,budget,if_pos hg,if_pos hg,if_pos hg]
    refine le_trans (div_le_div_of_nonneg_right
      (G.coded_mass_le R D α s M hg hw hn hu hm) (by positivity)) ?_
    rw [add_div]
    refine add_le_add le_rfl (div_le_self ?_ (one_le_pow₀ (by norm_num)))
    exact sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl
  simp [codedBudget,budget,hg]

variable [Fintype Ω]

omit [Fintype I] in
theorem signed_site_mono (X : Ω → RankData n H) (p : Ω → ℝ)
    (hp : ∀ G : Site n H m, 0 ≤ eval p (fun ω => G.flag (X ω)))
    (f g : Site n H m → ℝ) (hfg : ∀ G R, G.Realized R → f G ≤ g G) :
    eval p (fun ω => ∑ G, if G.Realized (X ω) then f G else 0) ≤
      eval p (fun ω => ∑ G, if G.Realized (X ω) then g G else 0) := by
  have he (v : Site n H m → ℝ) :
      eval p (fun ω => ∑ G, if G.Realized (X ω) then v G else 0) =
        ∑ G, eval p (fun ω => G.flag (X ω)) * v G := by
    simpa only [flag,ite_mul,one_mul,zero_mul,Signed.table] using
      (Signed.swap p (fun ω (G : Site n H m) => G.flag (X ω)) v).symm
  rw [he f,he g]
  refine sum_le_sum fun G _ => ?_
  by_cases hg : ∃ R, G.Realized R
  · obtain ⟨R,hr⟩ := hg
    exact mul_le_mul_of_nonneg_left (hfg G R hr) (hp G)
  push Not at hg
  simp [eval,flag,hg]

theorem signed_codedBudget_le (X : Ω → RankData n H) (p : Ω → ℝ)
    (hp : Positive p (coverRows m D X)) (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    eval p (fun ω => ∑ G : Site n H m, G.codedBudget (X ω) D α s M) ≤
      eval p (fun ω => ∑ G : Site n H m, G.budget (X ω) D M α) +
      eval p (fun ω => ∑ G : Site n H m,
        if G.Realized (X ω) then G.codedLoss D α s M else 0) := by
  let f (G : Site n H m) := Grid.total (G.codedPolicy D α s M).α / (2:ℝ)^(m-G.d.val/2)
  let g (G : Site n H m) := Grid.total (G.policy D M α).α / (2:ℝ)^(m-G.d.val/2)
  have he := signed_site_mono X p (fun G => hp (.inl G)) f
    (fun G => g G + G.codedLoss D α s M) (by
      intro G R hg
      simpa only [codedBudget,budget,if_pos hg] using G.codedBudget_le R D α s M hw hn hu hm)
  have hi (x y : ℝ) (P : Prop) [Decidable P] :
      (if P then x+y else 0) = (if P then x else 0) + (if P then y else 0) := by
    split <;> simp
  exact he.trans_eq (by simp only [g,budget,hi,eval,sum_add_distrib,mul_add])

end Site

variable (m M : ℕ) (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (D : Heights n I V.H) (α : I → ℝ)
    [Fintype A] (p : AcceptedWord P → ℝ)

local notation "ranksAt" => shifted P V
local notation "w₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H
local notation "p₀" => spread w₀ p

theorem signed_coded_budget (ht : ∑ x, p x = 1) (hp : Positive p (shiftSlack m M P V D))
    (hc : Positive p₀ (Site.coverRows m D ranksAt)) (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    ∃ s : Site.CoverSeed n m,
      eval p₀ (fun ω => ∑ G : Site n V.H m, if G.Realized (ranksAt ω)
        then G.codedLoss D α s M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α ∧
      eval p₀ (fun ω => ∑ G : Site n V.H m, G.codedBudget (ranksAt ω) D α s M) ≤
        516 / (2:ℝ)^m * Grid.total α := by
  obtain ⟨s,hs⟩ := Site.signed_coded_loss m M D α ranksAt p₀
    (spread_total _ _ (ShiftRows.normal V.H) ht) hc hw hn hu hm
  refine ⟨s,hs,(Site.signed_codedBudget_le D α s M ranksAt p₀ hc hw hn hu hm).trans ?_⟩
  exact (add_le_add (signed_budget m M P V D p ht hp α) hs).trans_eq (by ring)

theorem signed_coded_budget_rows (ht : ∑ x, p x = 1) (hp : Positive p (shiftSlack m M P V D))
    (hc : Positive p (averaged w₀ (Site.coverRows m D ranksAt))) (hw : D.weighted = false)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hm : 0 < m) :
    ∃ s : Site.CoverSeed n m,
      eval p₀ (fun ω => ∑ G : Site n V.H m, if G.Realized (ranksAt ω)
        then G.codedLoss D α s M else 0) ≤ 480 / (2:ℝ)^m * Grid.total α ∧
      eval p₀ (fun ω => ∑ G : Site n V.H m, G.codedBudget (ranksAt ω) D α s M) ≤
        516 / (2:ℝ)^m * Grid.total α :=
  signed_coded_budget m M P V D α p ht hp (spread_positive _ _ _ hc) hw hn hu hm

end
end IntervalSums.TurnRead.Physical.Direct

