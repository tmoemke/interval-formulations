/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawPair
public import IntervalSums.PacketRawLabels
public import IntervalSums.PacketVerifierPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An absolute payoff before randomized comparisons

Both labels use the lower edges of the actual final subdivision
cells. The subdivision is determined by the two rank blocks and
the coordinate function. No sampled seed or policy enters this score.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Heights
open Classical GridFit RankData Anchor.Subdivision Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m : ℕ} {I : Type} [Fintype I] (D : Heights n I H)
    (h : ℕ) (B C : Marks.Block) (d : Fin (Full.cap m)) (M : ℕ)

def rawSpan :=
  max (D.T h (B.hi+1) - D.T h B.lo) (D.T h (C.hi+1) - D.T h C.lo)

def rawView :=
  ShortHeader.absolute M (d,0,0) (D.T h B.lo) (D.T h (B.hi+1)) (D.rawSpan h B C)

def rawWitness :=
  Classical.choice (ShortHeader.witness M (d,0,0) B (D.T h) (D.separated h)
    ((D.start h).ge.trans ((D.separated h).strict.monotone (Nat.zero_le _)))
    (show D.T h (B.hi+1) - D.T h B.lo ≤ D.rawSpan h B C from le_max_left ..))

def rawCount (u : ℕ) :=
  pivotCount (D.rawWitness h B C d M).positions (D.T h u)

def rawLabel (u l : ℕ) := D.rawCount h B C d M u / (2^(m-d.val/2) / 2^l)

def ambiguous (u : ℕ) :=
  (D.rawWitness h B C d M).toBlockDescription.ambiguous u

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Heights

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    (R : RankData n V.H) (z : Z)

def rawPayoff (sel : Bool → Option Bool) :=
  if hp : sel ≠ fun _ => none then
    let p : Pattern := ⟨sel,hp⟩
    let h := RankData.level P (Scale.levels P V) z
    let i := R.index h (P.addr z).cut
    let D := heights P V μ hμ weighted
    let l := Cuts.requestBands V.H m h i p
    let q := 2 ^ l
    let label := fun b =>
      let u := endpointCut P z b
      D.rawLabel h (R.block h (R.index h u)) (R.block h i)
        (Cuts.requestDistance V.H m h i p b) M u.val l
    Target.payoff P (Scale.levels P V) p q z (Target.bucket q h (R.r (P.addr z).cut))
      (label false) (label true)
  else (P.addr z).score.eval 1 1

end
end IntervalSums.TurnRead.Physical
