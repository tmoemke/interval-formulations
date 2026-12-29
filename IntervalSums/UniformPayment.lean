/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCodecBudget
public import IntervalSums.PacketSignedSiteRecords
public import IntervalSums.PacketSignedSiteTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical mark tests admitted by the coded cells

The test charges a raw and a decoded pivot only when the true site
serves the address and the coded certificate also succeeds. Each
selected incidence has its full query weight in the coded policy.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]
variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (M : ℕ)
    (G : Site n V.H m) (R : RankData n V.H) (z : Z) (b : Bool)
    (α : I → ℝ) (s : Site.CoverSeed n m) (w : Z → ℝ)

local notation "D₀" => heights P V μ hμ false
local notation "endpt" => endpointCut P z b
local notation "policyAt" => G.codedPolicy D₀ α s M

open Comparison

def codedDelivered :=
  delivered P V μ hμ false M G z b ∧
  Anchor.Certified ((D₀).T G.h.val) (G.codedCells D₀ α s M).1
    (G.codedCells D₀ α s M).2 (endpt).val

def codedChargeAt (seed : PhysicalSeeds m M) :=
  if G.Realized R ∧ codedDelivered P V μ hμ M G z b α s then
    let A := G.actual D₀ M (fun _ : Unit => R) () seed
    2 / (2:ℝ)^(m-G.d.val/2) *
      ∑ i, toggle ((D₀).T G.h.val (endpt).val)
        ((A.W ()).positions i) (A.vector policyAt () i)
  else 0

def codedMarkTest (x y : ℝ) :=
  if codedDelivered P V μ hμ M G z b α s then
    toggle ((D₀).T G.h.val (endpt).val) x y
  else 0

theorem coded_delivered_weight (hs : codedDelivered P V μ hμ M G z b α s) :
    (policyAt).α ((P.addr z).index,b) = α (P.addr z).index := by
  obtain ⟨⟨_,hh,hd,_⟩,ht⟩ := hs
  have he : G.h.val = RankData.level P (Scale.levels P V) z := congrArg Fin.val hh
  have ha : (D₀).anchor ((P.addr z).index,b) = (endpt).val := by cases b <;> rfl
  change (D₀).certifiedWeight G.h.val α G.dir (some (G.codedCells D₀ α s M))
    ((P.addr z).index,b) = _
  unfold Heights.certifiedWeight
  exact if_pos ⟨he.symm,hd,by rw [ha]; exact ht⟩

theorem coded_charge_test (seed : PhysicalSeeds m M) (hr : G.Realized R) :
    let A := G.actual D₀ M (fun _ : Unit => R) () seed
    codedChargeAt P V μ hμ M G R z b α s seed = 2 / (2:ℝ)^(m-G.d.val/2) *
      ∑ i, codedMarkTest P V μ hμ M G z b α s ((A.W ()).positions i) (A.vector policyAt () i) := by
  intro A
  by_cases he : codedDelivered P V μ hμ M G z b α s <;>
    simp only [codedChargeAt,codedMarkTest,A,hr,he,true_and,if_true,if_false,sum_const_zero,mul_zero]

variable [Fintype Z]

def codedTest (x y : ℝ) :=
  ∑ z, |w z| * ∑ b, codedMarkTest P V μ hμ M G z b α s x y

theorem codedTest_le (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|) (x y : ℝ) :
    codedTest P V μ hμ M G α s w x y ≤ mismatch (policyAt).α (policyAt).u x y := by
  rw [codedTest,← sum_fiberwise univ (fun z => (P.addr z).index),mismatch]
  change _ ≤ ∑ j : I × Bool, if x ≤ (policyAt).u j ↔ y ≤ (policyAt).u j
    then 0 else |(policyAt).α j|
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  by_cases h : ∃ z, (P.addr z).index = i ∧ codedDelivered P V μ hμ M G z b α s
  · obtain ⟨z,rfl,hz⟩ := h
    rw [coded_delivered_weight P V μ hμ M G z b α s hz]
    have hn : 0 ≤ α (P.addr z).index := (hα _).symm ▸ sum_nonneg fun _ _ => abs_nonneg _
    rw [abs_of_nonneg hn,hα]
    split
    · rename_i ht
      refine le_of_eq (sum_eq_zero fun u hu => ?_)
      have he := (mem_filter.mp hu).2
      have hh : (policyAt).u ((P.addr z).index,b) =
          (D₀).T G.h.val (endpointCut P u b).val := by
        rw [← he]
        cases b <;> rfl
      rw [hh] at ht
      simp [codedMarkTest,toggle,ht]
    refine sum_le_sum fun u _ => ?_
    apply mul_le_of_le_one_right (abs_nonneg _)
    unfold codedMarkTest toggle
    split_ifs <;> norm_num
  have hz : ∀ z, (P.addr z).index = i → ¬ codedDelivered P V μ hμ M G z b α s := by
    simpa only [not_exists,not_and] using h
  have he : ∀ z ∈ univ.filter (fun z => (P.addr z).index = i),
      |w z| * codedMarkTest P V μ hμ M G z b α s x y = 0 := by
    intro z ht
    rw [codedMarkTest,if_neg (hz z (mem_filter.mp ht).2),mul_zero]
  rw [sum_eq_zero he]
  exact ite_nonneg le_rfl (abs_nonneg _)

end
end IntervalSums.TurnRead.Physical.Direct

