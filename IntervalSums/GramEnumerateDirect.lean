/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateRaw
public import IntervalSums.GramRationalSupplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Listing literal address columns without evaluating real prices
-/
namespace IntervalSums.Signed.Gram.Literal
open Upper Upper.NamedKey Upper.NamedKey.GridFit TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n : ℕ} {S A I Z : Type} [Fintype I] (m M : ℕ) (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) {w : Z → ℝ}
    (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)

def pairs (z : Z) (τ : Tag n m) : Fintype (PairRows M P V μ hμ weighted z τ) := by
  let R := T (F.level z)
  have he : ∀ i, (R i:ℝ) = (heights P V μ hμ weighted).T
      (RankData.level P (Scale.levels P V) z) i := by
    intro i
    rw [← F.level_eq]
    exact ht _ _
  letI : ∀ b, Fintype (Origin.RawColumns (offset P V z b τ) M
      (header M P V μ hμ weighted z b τ)) := fun b =>
    Raw.rawAt (Raw.distance V.H m (F.level z) τ.2.1 τ.1 b) M R
      (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
      (computed_distance P V z τ b F)
      (computed_header P V μ hμ weighted z τ b F R he M)
  infer_instance

def directColumns [Fintype Z] : Fintype (Column m M P V μ hμ weighted) := by
  letI : ∀ z, Fintype (PhysicalSeeds m M × (Σ τ : Tag n m, PairRows M P V μ hμ weighted z τ)) :=
    fun z => by
      letI := pairs m M P V μ hμ weighted F T ht z
      infer_instance
  infer_instance

def smallPairs (z : Z) (τ : Tag n m) : Fintype (SmallPair M P V μ hμ weighted z τ) := by
  let R := T (F.level z)
  have he : ∀ i, (R i:ℝ) = (heights P V μ hμ weighted).T
      (RankData.level P (Scale.levels P V) z) i := by
    intro i
    rw [← F.level_eq]
    exact ht _ _
  letI : ∀ b, Fintype (Origin.SmallRaw n (offset P V z b τ) M
      (header M P V μ hμ weighted z b τ)) := fun b =>
    Raw.smallAt (Raw.distance V.H m (F.level z) τ.2.1 τ.1 b) M R
      (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
      (computed_distance P V z τ b F)
      (computed_header P V μ hμ weighted z τ b F R he M) n
  infer_instance

def smallDirectColumns [Fintype Z] : Fintype (SmallColumn m M P V μ hμ weighted) := by
  letI : ∀ z, Fintype (PhysicalSeeds m M × (Σ τ : Tag n m, SmallPair M P V μ hμ weighted z τ)) :=
    fun z => by
      letI := smallPairs m M P V μ hμ weighted F T ht z
      infer_instance
  infer_instance

end IntervalSums.Signed.Gram.Literal
