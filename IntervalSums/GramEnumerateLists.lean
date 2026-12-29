/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateColumns
public import IntervalSums.GramEnumerateFrameList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coverage and lengths of the supplementary lists

For an abstract address type an explicit enumeration suffices to
supply the sorting key, by ranking its elements in that enumeration.
-/
namespace IntervalSums

def Enumeration.flat {α : Type} [DecidableEq α] (e : Enumeration α) : Enumerate.Flat α :=
  Enumerate.Flat.lift (fun x => e.entries.idxOf x)
    (fun x _ => (List.idxOf_inj (e.listed x)).mp)

namespace Enumerate.Flat

structure Complete {α : Type} (xs : List α) : Prop where
  nodup : xs.Nodup
  listed : ∀ x, x ∈ xs
  length : xs.length = Nat.card α

theorem complete (α : Type) [Flat α] [Fintype α] : Complete (elements α) :=
  ⟨nodup α,listed,length α⟩

end Enumerate.Flat

namespace Signed.Gram
open Upper Upper.NamedKey Upper.NamedKey.GridFit TurnRead.Physical TurnRead.Physical.Direct
  Upper.NamedKey.ExpandedPositions Enumerate

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H : ℕ} {S A I Z : Type} [Fintype I] (m M : ℕ)

namespace Incidence

variable (D : Heights n I H) (T : ℕ → ℕ → ℚ) (hT : ∀ h i, (T h i:ℝ) = D.T h i)
include hT

theorem siteList_complete : Flat.Complete (siteList m M D T hT) :=
  letI := siteFintype m M D T hT
  letI := siteKey m M D T hT
  Flat.complete _

theorem smallSiteList_complete : Flat.Complete (smallSiteList m M D T hT) :=
  letI := smallSiteFintype m M D T hT
  letI := smallSiteKey m M D T hT
  Flat.complete _

end Incidence

namespace Literal

variable [Fintype Z] [Flat Z] (P : Instance n A S I Z) {ε : ℝ}
    (V : Scale.Reduction n (Scale.scales P) ε) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w)
    (T : ℕ → ℕ → ℚ) (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ weighted).T h i)
    (hT : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)

theorem directList_complete :
    Flat.Complete (directList m M P V μ hμ weighted F T ht) :=
  letI := directColumns m M P V μ hμ weighted F T ht
  letI := pairsKey m M P V μ hμ weighted F T ht
  Flat.complete _

theorem smallDirectList_complete :
    Flat.Complete (smallDirectList m M P V μ hμ weighted F T ht) :=
  letI := smallDirectColumns m M P V μ hμ weighted F T ht
  letI := smallPairsKey m M P V μ hμ weighted F T ht
  Flat.complete _

theorem compressedList_complete :
    Flat.Complete (compressedList m M P V μ hμ F T hT) :=
  letI := compressedColumns m M P V μ hμ F T hT
  letI := sliceKey m M P V μ hμ F T hT
  Flat.complete _

end Literal
end Signed.Gram
end IntervalSums
