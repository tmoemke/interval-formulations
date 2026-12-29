/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramModel
public import IntervalSums.GramSitesAtHeight
public import IntervalSums.GramEnumerateExtra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the supplemental alphabets from rational data

Only the height of the rational scale plan enters the enumeration.
The real reduction and its headers occur in result types and proofs.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Direct Enumerate
  Upper.NamedKey.ExpandedPositions

set_option quotPrecheck false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    (P : Instance n A S I Z) (μ : I → ℝ) (d : Signed.Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P (d.model ε q hn he he')) w)
    (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P (d.model ε q hn he he') μ hμ weighted).T h i)
    (ht' : ∀ h i, (T h i : ℝ) = (heights P (d.model ε q hn he he') μ hμ false).T h i)

local notation "V₀" => d.model ε q hn he he'
local notation "H₀" => (d.plan ε q).height
local notation "E₀" => heights P V₀ μ hμ weighted
local notation "E₁" => heights P V₀ μ hμ false

section
open Signed.Gram.Literal

def pairAlphabet (z : Z) (τ : Tag n m) : Fintype (PairRows M P V₀ μ hμ weighted z τ) := by
  let R := T (F.level z)
  have heq : ∀ i, (R i:ℝ) = (E₀).T (RankData.level P (Scale.levels P V₀) z) i := by
    intro i
    rw [← F.level_eq]
    exact ht _ _
  letI : ∀ b, Fintype (Origin.RawColumns (offset P V₀ z b τ) M
      (header M P V₀ μ hμ weighted z b τ)) := fun b =>
    Signed.Gram.Raw.rawAt (Signed.Gram.Raw.distance H₀ m (F.level z) τ.2.1 τ.1 b) M R
      (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
      (computed_distance P V₀ z τ b F)
      (computed_header P V₀ μ hμ weighted z τ b F R heq M)
  infer_instance

def pairEquality (z : Z) (τ : Tag n m) : DecidableEq (PairRows M P V₀ μ hμ weighted z τ) := by
  let R := T (F.level z)
  have heq : ∀ i, (R i:ℝ) = (E₀).T (RankData.level P (Scale.levels P V₀) z) i := by
    intro i
    rw [← F.level_eq]
    exact ht _ _
  letI : ∀ b, DecidableEq (Origin.RawColumns (offset P V₀ z b τ) M
      (header M P V₀ μ hμ weighted z b τ)) := fun b =>
    Signed.Gram.Raw.rawAtEq (Signed.Gram.Raw.distance H₀ m (F.level z) τ.2.1 τ.1 b) M R
      (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
      (computed_distance P V₀ z τ b F)
      (computed_header P V₀ μ hμ weighted z τ b F R heq M)
  infer_instance

end

def localExtraAlphabet [Fintype Z] : Fintype (Extra m M P V₀ μ hμ weighted) := by
  letI : ∀ z, Fintype (PhysicalSeeds m M × (Σ τ : Tag n m, PairRows M P V₀ μ hμ weighted z τ)) :=
    fun z => by
      letI := pairAlphabet P μ d ε q hn he he' hμ weighted m M F T ht z
      infer_instance
  letI : ∀ G : Site n H₀ m, Fintype (G.Stage M × Origin.RawColumns G.d M (G.Header E₀ M)) :=
    fun G => by
      letI := Signed.Gram.Raw.rawAt G.d M (T G.h.val) G.lo.val (G.hi.val+1)
        G.left.val (G.right.val+1) rfl (Incidence.siteHeader_eq m M E₀ T ht G)
      infer_instance
  change Fintype (Column m M P V₀ μ hμ weighted ⊕
    (Σ G : Site n H₀ m, G.Stage M × Origin.RawColumns G.d M (G.Header E₀ M)) ⊕ ((I × Bool) ⊕ Z))
  infer_instance

def localExtraEquality [DecidableEq Z] [DecidableEq I] :
    DecidableEq (Extra m M P V₀ μ hμ weighted) := by
  letI : ∀ z, DecidableEq (PhysicalSeeds m M × (Σ τ : Tag n m, PairRows M P V₀ μ hμ weighted z τ)) :=
    fun z => by
      letI := pairEquality P μ d ε q hn he he' hμ weighted m M F T ht z
      infer_instance
  letI : ∀ G : Site n H₀ m, DecidableEq (G.Stage M × Origin.RawColumns G.d M (G.Header E₀ M)) :=
    fun G => by
      rw [← Incidence.siteHeader_eq m M E₀ T ht G]
      let f := Signed.Gram.Raw.rootDepth (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      letI := Signed.Gram.Raw.rawEq G.d M (Anchor.localBits (Upper.D M G.d.val)) f
        (Signed.Gram.Raw.rootCell (T G.h.val G.lo.val) f)
      infer_instance
  change DecidableEq (Column m M P V₀ μ hμ weighted ⊕
    (Σ G : Site n H₀ m, G.Stage M × Origin.RawColumns G.d M (G.Header E₀ M)) ⊕ ((I × Bool) ⊕ Z))
  infer_instance


def sliceAlphabet (z : Z) (τ : PairTag n H₀ m) : Fintype (PairSlice M P V₀ μ hμ z τ) := by
  let G := fun p => Literal.sitesAtHeight H₀ (F.level z) (Literal.F_le P V₀ z F) τ p
  letI : ∀ p, Fintype (Slice M E₁ (pairSites P V₀ z τ p)) := fun p => by
    rw [← Literal.sitesAtHeight_eq P V₀ z τ F p]
    change Fintype (Slice M E₁ (G p))
    letI : ∀ b, Fintype (Origin.SmallRaw n (G p b).d M ((G p b).Header E₁ M)) := fun b =>
      Signed.Gram.Raw.smallAt (G p b).d M (T (G p b).h.val) (G p b).lo.val ((G p b).hi.val+1)
        (G p b).left.val ((G p b).right.val+1) rfl
        (Incidence.siteHeader_eq m M E₁ T ht' (G p b)) n
    infer_instance
  infer_instance


def sliceEquality (z : Z) (τ : PairTag n H₀ m) : DecidableEq (PairSlice M P V₀ μ hμ z τ) := by
  let G := fun p => Literal.sitesAtHeight H₀ (F.level z) (Literal.F_le P V₀ z F) τ p
  letI : ∀ p, DecidableEq (Slice M E₁ (pairSites P V₀ z τ p)) := fun p => by
    rw [← Literal.sitesAtHeight_eq P V₀ z τ F p]
    change DecidableEq (Slice M E₁ (G p))
    letI : ∀ b, DecidableEq (Origin.SmallRaw n (G p b).d M ((G p b).Header E₁ M)) := fun b =>
      Signed.Gram.Raw.smallAtEq (G p b).d M (T (G p b).h.val) (G p b).lo.val ((G p b).hi.val+1)
        (G p b).left.val ((G p b).right.val+1) rfl
        (Incidence.siteHeader_eq m M E₁ T ht' (G p b)) n
    infer_instance
  infer_instance


def codedExtraAlphabet [Fintype Z] : Fintype (CompressedExtra P V₀ μ hμ m M) := by
  letI : ∀ z, Fintype (PhysicalSeeds m M × (Σ τ : PairTag n H₀ m, PairSlice M P V₀ μ hμ z τ)) :=
    fun z => by
      letI := sliceAlphabet P μ d ε q hn he he' hμ m M F T ht' z
      infer_instance
  letI : ∀ G : Site n H₀ m, Fintype (G.Stage M × Origin.SmallRaw n G.d M (G.Header E₁ M)) :=
    fun G => by
      letI := Signed.Gram.Raw.smallAt G.d M (T G.h.val) G.lo.val (G.hi.val+1)
        G.left.val (G.right.val+1) rfl (Incidence.siteHeader_eq m M E₁ T ht' G) n
      infer_instance
  change Fintype ((Σ G : Site n H₀ m, G.Stage M × Origin.SmallRaw n G.d M (G.Header E₁ M)) ⊕
      (Site n H₀ m ⊕ I × Bool) ⊕
      (Σ z, PhysicalSeeds m M × (Σ τ : PairTag n H₀ m, PairSlice M P V₀ μ hμ z τ)) ⊕
      ((I × Bool) ⊕ Z))
  infer_instance


def codedExtraEquality [DecidableEq Z] [DecidableEq I] : DecidableEq (CompressedExtra P V₀ μ hμ m M) := by
  letI : ∀ z, DecidableEq (PhysicalSeeds m M × (Σ τ : PairTag n H₀ m, PairSlice M P V₀ μ hμ z τ)) :=
    fun z => by
      letI := sliceEquality P μ d ε q hn he he' hμ m M F T ht' z
      infer_instance
  letI : ∀ G : Site n H₀ m, DecidableEq (G.Stage M × Origin.SmallRaw n G.d M (G.Header E₁ M)) :=
    fun G => by
      rw [← Incidence.siteHeader_eq m M E₁ T ht' G]
      let f := Signed.Gram.Raw.rootDepth (T G.h.val) G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      letI := Signed.Gram.Raw.smallEq G.d M (Anchor.localBits (Upper.D M G.d.val)) f
        (Signed.Gram.Raw.rootCell (T G.h.val G.lo.val) f) n
      infer_instance
  change DecidableEq ((Σ G : Site n H₀ m, G.Stage M × Origin.SmallRaw n G.d M (G.Header E₁ M)) ⊕
      (Site n H₀ m ⊕ I × Bool) ⊕
      (Σ z, PhysicalSeeds m M × (Σ τ : PairTag n H₀ m, PairSlice M P V₀ μ hμ z τ)) ⊕
      ((I × Bool) ⊕ Z))
  infer_instance

end IntervalSums.TurnRead.Physical.Build.Closed
