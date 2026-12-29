/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformScalarBound
public import IntervalSums.UniformPairTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar slack is determined by the joint address tag

The input counts, candidates and target buckets are fixed by the tag.
The two pairs of output counts can therefore be tested on its fibre.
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
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m)
    (R R' : RankData n V.H) (seed : PhysicalSeeds m M) (z : Z)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "memAt" => fun Y : RankData n V.H =>
  Turns.memory (Full.cap m) (RankData.index Y h₀ (Address.cut (P.addr z)))
local notation "tagAt" => pairTag m M P V μ hμ
local notation "sel" => rankSelection P V μ hμ false m M
local notation "picked" => codedSelection P V μ hμ α s M
local notation "outAt" => fun Y : RankData n V.H => codedCount P V μ hμ α s Y seed z
local notation "rawNum" => inputCount m M P V μ hμ false
local notation "rawAt" => rawPayoff P V μ hμ false m M

variable (ht : pairTag m M P V μ hμ R z = pairTag m M P V μ hμ R' z)
include ht

private theorem admitted_congr (b : Bool) :
    trueAdmitted M P V μ hμ α s R z b ↔ trueAdmitted M P V μ hμ α s R' z b := by
  let site (t : PairTag n V.H m) : Site n V.H m :=
    ⟨levelFin P V z,route t.1.1 b,offset P V z b t.1,(t.1.2.2.2.2.1 b).1,
      (t.1.2.2.2.2.1 b).2,t.1.2.2.2.2.2.1,t.1.2.2.2.2.2.2⟩
  have hs : selectedSite P V μ hμ false M R z b (m := m) =
      selectedSite P V μ hμ false M R' z b := congrArg site ht
  unfold trueAdmitted
  rw [hs]

theorem codedSlack_congr (w : ℝ)
    (hc : (outAt) R (picked R z) = (outAt) R' (picked R' z))
    (hs : (outAt) R (sel R z) = (outAt) R' (sel R' z)) :
    codedSlack P V μ hμ α s R seed z w = codedSlack P V μ hμ α s R' seed z w := by
  have hr : sel R z = sel R' z := congrArg (fun t => t.1.1) ht
  have hp : picked R z = picked R' z := pairTag_selection P V μ hμ R z _ α s ht
  have hu : (memAt) R = (memAt) R' := congrArg (fun t => t.1.2.1) ht
  have hx : rawNum R z = rawNum R' z :=
    congrArg (fun t => fun b => (t.1.2.2.2.1 b).val) ht
  have hb : bucketAt m M P V μ hμ false R z = bucketAt m M P V μ hμ false R' z :=
    congrArg (fun t => t.1.2.2.1.val) ht
  have hy (p : Bool → Option Bool) :
      Target.bucket (2^bands P V z m ((memAt) R) p) h₀ (R.r (P.addr z).cut) =
      Target.bucket (2^bands P V z m ((memAt) R') p) h₀ (R'.r (P.addr z).cut) :=
    congrArg (fun t => (t.2.2 p).val) ht
  dsimp only at hu hc hs
  have hsum (b : Bool) :
      (∑ G, codedChargeAt P V μ hμ M G R z b α s seed) =
      ∑ G, codedChargeAt P V μ hμ M G R' z b α s seed := by
    rw [coded_count_charge,coded_count_charge,admitted_congr P V μ hμ α s R R' z ht b,
      hs,hx,hr,hu]
  rw [codedSlack,codedSlack,codedBill,codedBill,fee_read,fee_read,selectionLoss,selectionLoss,
    raw_evaluate,raw_evaluate,codedValue,codedValue,codedPayoff,codedPayoff]
  simp_rw [hsum,hc,hy,hx,hb,hr,hp,hu]

end
end IntervalSums.TurnRead.Physical.Direct

