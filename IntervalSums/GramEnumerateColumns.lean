/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateRawList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Equality and deterministic runtime lists of all address columns
-/
namespace IntervalSums.Signed.Gram.Literal
open Upper Upper.NamedKey Upper.NamedKey.GridFit TurnRead.Physical TurnRead.Physical.Direct
  Enumerate

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n : ℕ} {S A I Z : Type} [Fintype I] (m M : ℕ) (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) {w : Z → ℝ}
    (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)

def pairsKey (z : Z) (τ : Tag n m) : Flat (PairRows M P V μ hμ weighted z τ) := by
  let R := T (F.level z)
  have he : ∀ i, (R i:ℝ) = (heights P V μ hμ weighted).T
      (RankData.level P (Scale.levels P V) z) i := by
    intro i
    rw [← F.level_eq]
    exact ht _ _
  letI : ∀ b, Flat (Origin.RawColumns (offset P V z b τ) M
      (header M P V μ hμ weighted z b τ)) := fun b => by
    rw [← computed_header P V μ hμ weighted z τ b F R he M,← computed_distance P V z τ b F]
    let d := Raw.distance V.H m (F.level z) τ.2.1 τ.1 b
    let f := Raw.rootDepth R (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
    exact Flat.raw d M (Anchor.localBits (D M d.val)) f
      (Raw.rootCell (R (τ.2.2.2.2.1 b).1.val) f)
  infer_instance

def directEq [DecidableEq Z] : DecidableEq (Column m M P V μ hμ weighted) := by
  letI : ∀ z, DecidableEq (PhysicalSeeds m M × (Σ τ : Tag n m, PairRows M P V μ hμ weighted z τ)) :=
    fun z => by
      letI := pairsKey m M P V μ hμ weighted F T ht z
      exact Flat.equality _
  infer_instance

def directList [Fintype Z] [Flat Z] : List (Column m M P V μ hμ weighted) :=
  letI := directColumns m M P V μ hμ weighted F T ht
  letI := pairsKey m M P V μ hμ weighted F T ht
  Flat.elements _

def smallPairsKey (z : Z) (τ : Tag n m) : Flat (SmallPair M P V μ hμ weighted z τ) := by
  let R := T (F.level z)
  have he : ∀ i, (R i:ℝ) = (heights P V μ hμ weighted).T
      (RankData.level P (Scale.levels P V) z) i := by
    intro i
    rw [← F.level_eq]
    exact ht _ _
  letI : ∀ b, Flat (Origin.SmallRaw n (offset P V z b τ) M
      (header M P V μ hμ weighted z b τ)) := fun b => by
    rw [← computed_header P V μ hμ weighted z τ b F R he M,← computed_distance P V z τ b F]
    let d := Raw.distance V.H m (F.level z) τ.2.1 τ.1 b
    let f := Raw.rootDepth R (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
    exact Flat.small n d M (Anchor.localBits (D M d.val)) f
      (Raw.rootCell (R (τ.2.2.2.2.1 b).1.val) f)
  infer_instance

def smallDirectEq [DecidableEq Z] : DecidableEq (SmallColumn m M P V μ hμ weighted) := by
  letI : ∀ z, DecidableEq (PhysicalSeeds m M × (Σ τ : Tag n m, SmallPair M P V μ hμ weighted z τ)) :=
    fun z => by
      letI := smallPairsKey m M P V μ hμ weighted F T ht z
      exact Flat.equality _
  infer_instance

def smallDirectList [Fintype Z] [Flat Z] : List (SmallColumn m M P V μ hμ weighted) :=
  letI := smallDirectColumns m M P V μ hμ weighted F T ht
  letI := smallPairsKey m M P V μ hμ weighted F T ht
  Flat.elements _

variable (hT : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)

def sliceKey (z : Z) (τ : PairTag n V.H m) : Flat (PairSlice M P V μ hμ z τ) := by
  letI : ∀ p, Flat (Slice M (heights P V μ hμ false) (pairSites P V z τ p)) := fun p => by
    rw [← sitesAt_eq P V z τ F p]
    letI := Incidence.smallSiteKey m M (heights P V μ hμ false) T hT
    infer_instance
  infer_instance

def compressedEq [DecidableEq Z] : DecidableEq (PairColumn m M P V μ hμ) := by
  letI : ∀ z, DecidableEq (PhysicalSeeds m M × (Σ τ : PairTag n V.H m, PairSlice M P V μ hμ z τ)) :=
    fun z => by
      letI := sliceKey m M P V μ hμ F T hT z
      exact Flat.equality _
  infer_instance

def compressedList [Fintype Z] [Flat Z] : List (PairColumn m M P V μ hμ) :=
  letI := compressedColumns m M P V μ hμ F T hT
  letI := sliceKey m M P V μ hμ F T hT
  Flat.elements _

end IntervalSums.Signed.Gram.Literal
