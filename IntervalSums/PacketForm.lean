/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketCommon
public import IntervalSums.PacketExactParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An LP for every word length and every mixed norm

We count the nonnegativity constraints separately from the affine
equations. This file proves the approximation for the common LP.
It does not bound the time to find the equations.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)


variable [Fintype A] [Fintype S] [Fintype Z] 

local notation "layoutAt" => packetLayout P V hε hε' μ hμ weighted hn m M
local notation "Y₀" => Direct.projection m M P V μ hμ weighted
local notation "dataAt" => Direct.supplement m M P V μ hμ weighted
local notation "emptyAt" => blankRaw P V m M

local notation "c₀" => Direct.Extra m M P V μ hμ weighted
abbrev JointColumns := Program.AugmentedColumn P layoutAt c₀

local notation "cols" => JointColumns P V hε hε' μ hμ weighted hn m M
local notation "axes" => Signed.axes n A Z
local notation "fields" => Signed.Fields cols axes

def jointRegion :=
  Signed.region P (Program.augmentedRecords P layoutAt
    (fun x z => (Scale.ranks P V x.val).r (P.addr z).cut)
    (RankData.level P (Scale.levels P V)) dataAt) Y₀

local notation "poly" => jointRegion P V hε hε' μ hμ weighted hn m M

theorem finite_columns : Finite cols := by
  letI : Finite c₀ := by unfold Direct.Extra; infer_instance
  infer_instance

instance columnsFintype : Fintype cols :=
  letI := finite_columns P V hε hε' μ hμ weighted hn m M
  Fintype.ofFinite _

theorem joint_linear :
    ∃ row : fields → fields → ℝ,
      ∀ e v, (e,v) ∈ poly ↔ ∃ w : cols → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, Signed.pack 1 w (Sum.elim e v) j * row i j = 0 := by
  exact Signed.lp P _ _

theorem joint_approx [Nonempty I] {ν : I → ℝ} {p : Exponent}
    (hν : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1) (hM : 0 < M)
    (hc : AnchorCase (heights P V μ hμ weighted) ν p m M)
    (hm : 96192 ≤ (2:ℝ)^m * ε) :
    Approx (fun z => (P.addr z).index) ν p ε (jointHull P) poly :=
  common_approx P V hε hε' μ hμ weighted hn m M _ _ hν hs hM hc hm

end
end IntervalSums.TurnRead.Physical
