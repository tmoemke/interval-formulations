/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSiteScore
public import IntervalSums.PacketSignedSiteTest
public import IntervalSums.PacketSignedPartition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed sum of the two direct comparison charges at all addresses

Each site is tested on its served addresses before any estimate is
applied. Thus the decomposition into local charges is an equality
for each rank vector and seed, irrespective of the coefficient's sign.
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


variable {Ω : Type} (X : Ω → RankData n V.H) (α : I → ℝ)
    (w : Z → ℝ) (s : PhysicalSeeds m M)

local notation "pay" => G.payment D₀ M X α (test P V μ hμ weighted M G w)
local notation "policyAt" => G.policy D₀ M α

theorem site_test_at (ω : Ω) (hr : G.Realized (X ω)) :
    let A := G.actual D₀ M X ω s
    chargeAt P V μ hμ weighted M G (X ω) z b α s =
      2 / (2:ℝ)^(m-G.d.val/2) * ∑ i, markedTest P V μ hμ weighted M G z b
        ((A.W ()).positions i) (A.vector policyAt () i) := by
  intro A
  by_cases hs : delivered P V μ hμ weighted M G z b
  · rw [chargeAt,if_pos ⟨hr,hs⟩]
    have he : (G.pair M X ω s).search D₀ G.h.val G.d G.dir α = policyAt := by
      unfold Site.policy
      rw [G.cells_eq (X ω) D₀ M hr]
      rfl
    change 2 / (2:ℝ)^(m-G.d.val/2) *
      (G.pair M X ω s).disagreements D₀ G.h.val G.d G.dir α (endpt).val = _
    rw [PairSample.disagreements,he]
    simp only [markedTest,if_pos hs]
    rfl
  simp only [chargeAt,hs,and_false,if_false,markedTest,sum_const_zero,mul_zero]

variable [Fintype Z]

theorem site_payment (ω : Ω) :
    pay ω s = ∑ z, |w z| * ∑ b, chargeAt P V μ hμ weighted M G (X ω) z b α s := by
  by_cases hr : G.Realized (X ω)
  · rw [Site.payment,if_pos hr]
    simp_rw [fun z b => site_test_at P V μ hμ weighted M G z b X α s ω hr]
    unfold Site.score test
    dsimp only
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum,← mul_sum,mul_left_comm]
    exact congrArg (|w z| * ·) (congrArg (2 / (2:ℝ)^(m-G.d.val/2) * ·) sum_comm)
  simp only [Site.payment,hr,if_false,chargeAt,false_and,sum_const_zero,mul_zero]

theorem payments_sum (ω : Ω) :
    (∑ G : Site n V.H m, G.payment D₀ M X α (test P V μ hμ weighted M G w) ω s) =
      ∑ z, |w z| * ∑ b, charge P V μ hμ weighted α (X ω) s z b := by
  simp_rw [fun G => site_payment P V μ hμ weighted M G X α w s ω]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum,sum_comm]
  exact congrArg (|w z| * ·) (sum_congr rfl fun b _ =>
    charges_split P V μ hμ weighted M (X ω) z b α s)

variable [Fintype Ω] (p : Ω → ℝ)

local notation "fresh" => Law.uniform (PhysicalSeeds m M)

theorem charges_bound (hp : Positive p (siteRecords m M D₀ X))
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |w z|) :
    eval p (fun ω => (fresh).avg (fun s =>
      ∑ z, |w z| * ∑ b, charge P V μ hμ weighted α (X ω) s z b)) ≤
      4 * eval p (fun ω => ∑ G : Site n V.H m, G.budget (X ω) D₀ M α) := by
  let f := fun (G : Site n V.H m) => G.payment D₀ M X α (test P V μ hμ weighted M G w)
  have he (ω : Ω) : (fresh).avg (fun s =>
      ∑ z, |w z| * ∑ b, charge P V μ hμ weighted α (X ω) s z b) =
      ∑ G, (fresh).avg (f G ω) := by
    rw [← Law.avg_sum _ (fun G => f G ω)]
    exact (fresh).avg_congr fun _ _ => (payments_sum P V μ hμ weighted M X α w _ ω).symm
  have hg (G : Site n V.H m) := G.payment_bound D₀ M X p α (test P V μ hμ weighted M G w)
    hp (test_le P V μ hμ weighted M G α w hα)
  simp_rw [he]
  have swap (v : Site n V.H m → Ω → ℝ) :
      eval p (fun ω => ∑ G, v G ω) = ∑ G, eval p (v G) := by
    simp only [eval,mul_sum]
    exact sum_comm
  rw [swap (fun G ω => (fresh).avg (f G ω)),
    swap (fun G ω => G.budget (X ω) D₀ M α),mul_sum]
  exact sum_le_sum fun G _ => hg G

end
end IntervalSums.TurnRead.Physical.Direct
