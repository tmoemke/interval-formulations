/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSelectSite
public import IntervalSums.UniformBundle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Expressing a candidate test in the coordinates of the packet

The adjacent block must exist. We do not assume that its coded cells
identify the block containing the queried endpoint.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ)
    (s : Site.CoverSeed n m) (M : ℕ) (R : RankData n V.H) (z : Z) (b c : Bool)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "k₀" => PatternRoles.lookup V.H m h₀ (Turns.memory _ j₀) b
local notation "D₀" => heights P V μ hμ false
local notation "mode" => EndpointMode.coded (Site.rule D₀ α s)
local notation "T₀" => Heights.T (heights P V μ hμ mode) h₀
local notation "endpt" => Fin.val (endpointCut P z b)

private theorem opt_test {X : Type} (q : Prop) [Decidable q] (x : X) (F : X → Prop) :
    (∃ G, (if q then some x else none) = some G ∧ F G) ↔ q ∧ F x := by
  by_cases h : q <;> simp [h]

theorem admits_iff :
    codedAdmits P V μ hμ α s M z b (candidateSite P V R m z b c) ↔
      let i := candidateIndex j₀ b c
      let d := if c then k₀ else PatternRoles.singleton m
      (i ∈ R.occupied h₀ ∧ d.val / 2 < m ∧
        (c = true → 0 < d.val ∧ (if b then j₀+1 = i else i+1 = j₀))) ∧
      Cuts.certifies T₀ (some (Cuts.mappedCells mode R h₀ i j₀ T₀ d M)) endpt := by
  rw [physical_rule]
  unfold codedAdmits candidateSite
  dsimp only
  rw [opt_test]
  apply and_congr_right
  intro _
  constructor
  · exact fun h => ⟨_,rfl,h⟩
  · rintro ⟨x,hx,h⟩
    cases Option.some.inj hx
    exact h

theorem admits_self :
    codedAdmits P V μ hμ α s M z b (candidateSite P V R m z b false) ↔
      0 < m ∧ Cuts.certifies T₀
        (some (Cuts.mappedCells mode R h₀ j₀ j₀ T₀ (PatternRoles.singleton m) M)) endpt := by
  rw [admits_iff]
  simp [candidateIndex,PatternRoles.singleton,R.index_mem]

theorem admits_near :
    codedAdmits P V μ hμ α s M z b (candidateSite P V R m z b true) ↔
      let i := if b then j₀+1 else j₀-1
      0 < (k₀).val ∧ (k₀).val / 2 < m ∧ i ∈ R.occupied h₀ ∧
        (if b then j₀+1 = i else i+1 = j₀) ∧
        Cuts.certifies T₀ (some (Cuts.mappedCells mode R h₀ i j₀ T₀ k₀ M)) endpt := by
  rw [admits_iff]
  simp only [candidateIndex,if_true,true_implies]
  exact ⟨fun h => ⟨h.1.2.2.1,h.1.2.1,h.1.1,h.1.2.2.2,h.2⟩,
    fun h => ⟨⟨h.2.2.1,h.2.1,h.1,h.2.2.2.1⟩,h.2.2.2.2⟩⟩

end
end IntervalSums.TurnRead.Physical.Direct
