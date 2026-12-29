/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedServing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single-pivot test summing exactly the served addresses

Every address in the test passes the policy's height, direction and
certificate checks. This lets us majorize its contribution by the
full mismatch at the corresponding query anchor.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]
variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (M : ℕ)
    (G : Site n V.H m) (R : RankData n V.H) (z : Z) (b : Bool)

local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "i₀" => R.index h₀ (endpointCut P z b)
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "endpt" => endpointCut P z b
local notation "dist" => distance P V z m (Turns.memory _ j₀) sel b


open Comparison

variable (α : I → ℝ) (w : Z → ℝ)

local notation "policyAt" => G.policy D₀ M α

theorem delivered_weight (hs : delivered P V μ hμ weighted M G z b) :
    (policyAt).α ((P.addr z).index,b) = α (P.addr z).index := by
  obtain ⟨_,hh,hd,_,_,c,hc,ht⟩ := hs
  cases Option.some.inj hc
  have he : G.h.val = h₀ := congrArg Fin.val hh
  have ha : (D₀).anchor ((P.addr z).index,b) = (endpt).val := by cases b <;> rfl
  change (D₀).certifiedWeight G.h.val α G.dir (some (G.cells D₀ M)) ((P.addr z).index,b) = _
  rw [Heights.certifiedWeight_some]
  apply if_pos
  exact ⟨he.symm,hd,by rw [ha,he]; exact ht⟩

def toggle (r x y : ℝ) := if x ≤ r ↔ y ≤ r then (0:ℝ) else 1

def markedTest (x y : ℝ) :=
  if delivered P V μ hμ weighted M G z b then
    toggle ((D₀).T G.h.val (endpt).val) x y
  else 0

theorem marked_le (x y : ℝ) :
    |w z| * markedTest P V μ hμ weighted M G z b x y ≤
      |w z| * if x ≤ (policyAt).u ((P.addr z).index,b) ↔
         y ≤ (policyAt).u ((P.addr z).index,b) then 0 else
        (if (policyAt).α ((P.addr z).index,b) = α (P.addr z).index then 1 else 0) := by
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he : (policyAt).u ((P.addr z).index,b) = (D₀).T G.h.val (endpt).val := by
    cases b <;> rfl
  rw [markedTest,he]
  split
  · rename_i h
    rw [if_pos (delivered_weight P V μ hμ weighted M G z b α h)]
    exact le_rfl
  split_ifs <;> norm_num

variable [Fintype Z]

def test (x y : ℝ) :=
  ∑ z, |w z| * ∑ b, markedTest P V μ hμ weighted M G z b x y

theorem test_le (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|) (x y : ℝ) :
    test P V μ hμ weighted M G w x y ≤ mismatch (policyAt).α (policyAt).u x y := by
  let f (i : I) (b : Bool) :=
    if x ≤ (policyAt).u (i,b) ↔ y ≤ (policyAt).u (i,b) then (0:ℝ) else
      if (policyAt).α (i,b) = α i then 1 else 0
  refine le_trans (b := ∑ z, ∑ b, |w z| * f (P.addr z).index b) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun b _ => marked_le P V μ hμ weighted M G z b α w x y
  rw [← sum_fiberwise univ (fun z => (P.addr z).index),mismatch]
  change _ ≤ ∑ j : I × Bool, if x ≤ (policyAt).u j ↔ y ≤ (policyAt).u j then 0 else |(policyAt).α j|
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  have he (z : Z) (hz : z ∈ univ.filter (fun z => (P.addr z).index = i)) :
      |w z| * f (P.addr z).index b = |w z| * f i b := by rw [(mem_filter.mp hz).2]
  rw [sum_congr rfl he,← sum_mul,← hα]
  change α i * f i b ≤ if x ≤ (policyAt).u (i,b) ↔ y ≤ (policyAt).u (i,b)
    then 0 else |(policyAt).α (i,b)|
  unfold f
  split
  · rw [mul_zero]
  split
  · rename_i h
    rw [h,mul_one]
    exact le_abs_self _
  rw [mul_zero]
  exact abs_nonneg _

end
end IntervalSums.TurnRead.Physical.Direct
