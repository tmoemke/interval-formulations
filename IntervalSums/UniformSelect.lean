/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCodecBudget
public import IntervalSums.PacketSignedServing
public import IntervalSums.PacketSignedTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Candidate sites for the coded choice of each endpoint
-/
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

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "endpt" => endpointCut P z b
local notation "k₀" => PatternRoles.lookup V.H m h₀ (Turns.memory _ j₀) b

def candidateIndex (j : ℕ) (b c : Bool) :=
  if c then (if b then j+1 else j-1) else j

def candidateDir (b c : Bool) : Option Bool := if c then some b else none


def candidateSite : Option (Site n V.H m) :=
  let i := candidateIndex j₀ b c
  let d := if c then k₀ else PatternRoles.singleton m
  let ok := i ∈ R.occupied h₀ ∧ d.val / 2 < m ∧
    (c = true → 0 < d.val ∧ (if b then j₀+1 = i else i+1 = j₀))
  if ok then some ⟨⟨h₀,Nat.lt_succ_of_le ((Scale.levels P V).height_le _)⟩,
    candidateDir b c,d,(ends R h₀ i).1,(ends R h₀ i).2,
    (ends R h₀ j₀).1,(ends R h₀ j₀).2⟩ else none

def candidates := candidateSite P V R m z

end Candidate

variable {m : ℕ} (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ)
    (s : Site.CoverSeed n m) (M : ℕ) (R : RankData n V.H) (z : Z) (b c : Bool)

local notation "D₀" => heights P V μ hμ false
local notation "endpt" => endpointCut P z b

def codedAdmits (g : Option (Site n V.H m)) :=
  ∃ G, g = some G ∧ Anchor.Certified ((D₀).T G.h.val)
    (G.codedCells D₀ α s M).1 (G.codedCells D₀ α s M).2 (endpt).val

def codedSelection : Option Bool :=
  if codedAdmits P V μ hμ α s M z b (candidateSite P V R m z b false) then some false
  else if codedAdmits P V μ hμ α s M z b (candidateSite P V R m z b true) then some true
  else none

def selectionLoss : ℝ :=
  if codedSelection P V μ hμ α s M R z = rankSelection P V μ hμ false m M R z then 0 else 1
