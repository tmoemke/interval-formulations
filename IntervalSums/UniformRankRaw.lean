/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAmbiguityPair
public import IntervalSums.PacketSignedNumbers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact physical subdivision labels at every resolution

A physical raw mark cannot be ambiguous at the prescribed precision.
Thus its count at an anchor is the exact bucket, before and after the
two arguments are coarsened to their common resolution.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (R : RankData n V.H) (z : Z)
local notation "D₀" => heights P V μ hμ false
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))

theorem physical_label (hn : 0 < n) (hp : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (b : Bool) (d : Fin (Full.cap m)) (l : ℕ) (hl : l ≤ m - d.val / 2) :
    (D₀).rawLabel h₀ (R.block h₀ (R.index h₀ (endpointCut P z b))) (R.block h₀ j₀)
      d M (endpointCut P z b).val l =
    Target.bucket (2^l) h₀ (R.r (endpointCut P z b)) := by
  let t := endpointCut P z b
  let i := R.index h₀ t
  let x : PairSample m M := ⟨R.block h₀ i,R.block h₀ j₀,Classical.choice inferInstance⟩
  have ha : (D₀).anchor ((P.addr z).index,b) = t.val := by cases b <;> rfl
  have hz : (x.ambiguous D₀ h₀ d t.val : ℝ) = 0 := by
    have hu := Ambiguity.size_physical R D₀ h₀ i j₀ d ((P.addr z).index,b) hn rfl hp
    rw [Ambiguity.size,ha] at hu
    exact (div_eq_zero_iff.mp hu).resolve_right (by unfold Full.resolution; positivity)
  have he := x.exact_diff D₀ h₀ d R t rfl
  rw [hz,abs_nonpos_iff,sub_eq_zero] at he
  rw [Heights.rawLabel,bucket_count _ _ hl]
  exact congrArg (fun q : ℕ => q / (2^(m-d.val/2) / 2^l)) (Nat.cast_injective (R := ℝ) he)

end
end IntervalSums.TurnRead.Physical.Direct
