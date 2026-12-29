/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformGate
public import IntervalSums.UniformPairRecords
public import IntervalSums.UniformDirect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The fixed inequality table for the uniform size bound

The compressed packet table, supplemental observations, physical
covers and joint endpoint pattern tests all precede the choice of
the objective and the comparison seed.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed Direct
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hn : 0 < n) (m M : ℕ)

local notation "storage" => fixedFamily P V hε hε' μ hμ hn m M
local notation "D₀" => heights P V μ hμ false
local notation "ranksAt" => shifted P V
local notation "w₀" => ShiftRows.weights (Ω := AcceptedWord P) V.H
local notation "extraAt" => SmallExtra m M P V μ hμ false
local notation "colsAt" => PairColumn m M P V μ hμ

abbrev UniformColumns :=
  Program.Compact m Z (Upper.Uniform.Table (storage)) ⊕
    extraAt ⊕ (Site n V.H m ⊕ I × Bool) ⊕ colsAt

variable (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ)

local notation "firstAt" => fixedRecords P V hε hε' μ hμ hn m M a g
local notation "dataAt" => supplement m M P V μ hμ false
local notation "coverAt" => Site.coverRows m D₀ ranksAt
local notation "testsAt" => pairRecords m M P V μ hμ ranksAt

def uniformRecords (x : AcceptedWord P) : UniformColumns P V hε hε' μ hμ hn m M → ℝ
  | .inl c => firstAt x c
  | .inr (.inl c) => dataAt x (restore m M P V μ hμ false c)
  | .inr (.inr (.inl c)) => averaged w₀ coverAt x c
  | .inr (.inr (.inr c)) => averaged w₀ testsAt x c

local notation "rowsAt" => uniformRecords P V hε hε' μ hμ hn m M a g

theorem uniform_nonneg (x : AcceptedWord P) (c : UniformColumns P V hε hε' μ hμ hn m M) :
    0 ≤ rowsAt x c := by
  rcases c with c|c|c|c
  · exact fixed_nonneg P V hε hε' μ hμ hn m M a g x c
  · exact supplement_nonneg _ _ _ _ _ _ _ x _
  · exact averaged_nonneg w₀ coverAt (ShiftRows.nonneg _) (Site.coverRows_nonneg _ _ _) x c
  · exact averaged_nonneg w₀ testsAt (ShiftRows.nonneg _) (pair_nonneg _ _ _ _ _ _ _) x c

variable [Fintype A] (p : AcceptedWord P → ℝ)
    (hp : Positive p (uniformRecords P V hε hε' μ hμ hn m M a g))
include hp

theorem uniform_positive :
    Positive p firstAt ∧ Positive p dataAt ∧
      Positive (spread w₀ p) coverAt ∧ Positive (spread w₀ p) testsAt := by
  refine ⟨fun c => hp (.inl c),?_,
    spread_positive w₀ p coverAt (fun c => hp (.inr (.inr (.inl c)))),
    spread_positive w₀ p testsAt (fun c => hp (.inr (.inr (.inr c))))⟩
  intro e
  by_cases he : ∃ x, dataAt x e ≠ 0
  · obtain ⟨x,hx⟩ := he
    obtain ⟨c,rfl⟩ := restore_nonzero m M P V μ hμ false x e hx
    exact hp (.inr (.inl c))
  push Not at he
  simp [Signed.table,Signed.eval,he]

end
end IntervalSums.TurnRead.Physical
