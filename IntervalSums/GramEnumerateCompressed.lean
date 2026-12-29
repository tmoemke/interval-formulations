/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateSites
public import IntervalSums.GramRationalCompressed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable alphabets of the joint compressed pair records
-/
namespace IntervalSums.Signed.Gram.Literal
open Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H : ℕ} {S A I Z B : Type} [Fintype I] (m M : ℕ)

@[macro_inline] def jointAlphabet [Fintype B] [DecidableEq B] (E : Heights n I H) (G : B → Site n H m)
    (T : ℕ → ℕ → ℚ) (ht : ∀ h i, (T h i : ℝ) = E.T h i) : Fintype (Slice M E G) := by
  letI : ∀ b, Fintype (Origin.SmallRaw n (G b).d M ((G b).Header E M)) := fun b =>
    Raw.smallAt (G b).d M (T (G b).h.val) (G b).lo.val ((G b).hi.val+1)
      (G b).left.val ((G b).right.val+1) rfl (Incidence.siteHeader_eq m M E T ht (G b)) n
  infer_instance

variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) {w : Z → ℝ}
    (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)

def sliceAlphabet (z : Z) (τ : PairTag n V.H m) : Fintype (PairSlice M P V μ hμ z τ) := by
  letI : ∀ p, Fintype (Slice M (heights P V μ hμ false) (pairSites P V z τ p)) := fun p => by
    rw [← sitesAt_eq P V z τ F p]
    exact jointAlphabet m M _ _ T ht
  infer_instance

def compressedColumns [Fintype Z] : Fintype (PairColumn m M P V μ hμ) := by
  letI : ∀ z, Fintype (PhysicalSeeds m M × (Σ τ : PairTag n V.H m, PairSlice M P V μ hμ z τ)) :=
    fun z => by
      letI := sliceAlphabet m M P V μ hμ F T ht z
      infer_instance
  infer_instance

end IntervalSums.Signed.Gram.Literal
