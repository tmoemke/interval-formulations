/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawPayoff
public import IntervalSums.PacketRawArgument

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing one predicted, raw or exact argument

The per-pivot test is unweighted. Its contribution is two units at
the resolution of the selected source. Ambiguity is measured on the
same subdivision before applying the comparison policy.
-/
namespace IntervalSums.TurnRead.Physical.PairSample
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m M : ℕ} {I : Type} [Fintype I] (D : Heights n I H)
  (h : ℕ) (d : Fin (Full.cap m)) (dir : Option Bool)
  (α : I → ℝ) (x : PairSample m M) (u : ℕ)

local notation "depth" => m-d.val/2

def prediction (l : ℕ) (hl : l ≤ m-d.val/2) : ℕ :=
  (point (Grid.dyadic (Nat.zero_le l) hl)
    ((x.origin D h d).vector (x.search D h d dir α) ()) (D.T h u)).val

def ambiguous := D.ambiguous h x.src x.dst d M u

theorem raw_diff :
    let v := (x.origin D h d).vector (x.search D h d dir α) ()
    |(pivotCount v (D.T h u) : ℝ) - D.rawCount h x.src x.dst d M u| ≤
      x.disagreements D h d dir α u := by
  intro v
  rw [Heights.rawCount,pivotCount_cast,pivotCount_cast,abs_sub_comm]
  exact prefix_diff (D.rawWitness h x.src x.dst d M).positions v (D.T h u)

variable (L : Levels I H) (p : Pattern) (i : I) (b : Bool) (v l : ℕ) (hl : l ≤ m-d.val/2)

theorem prediction_raw :
    |Target.argument L p (2^l) i b v (x.prediction D h d dir α u l hl) -
      Target.argument L p (2^l) i b v (D.rawLabel h x.src x.dst d M u l)| ≤
        2 / (2:ℝ)^l + 2 / (2:ℝ)^(depth) * x.disagreements D h d dir α u := by
  rw [prediction,point_count _ ((x.origin D h d).vector_ordered (x.search D h d dir α) ()) _ hl]
  exact Target.argument_charge L p i b v hl _ _ (x.raw_diff D h d dir α u)

variable (R : RankData n H) (t : Fin (n+1)) (he : x.src = R.block h (R.index h t))

include he in
set_option maxHeartbeats 600000 in
theorem exact_diff :
    |(D.rawCount h x.src x.dst d M t.val : ℝ) - Target.bucket (2^(depth)) h (R.r t)| ≤
      (x.ambiguous D h d t.val : ℝ) := by
  rw [ambiguous,he]
  let B := R.block h (R.index h t)
  exact pivot_ambiguity (a := m-d.val/2) (D := Upper.D M d.val)
    (f := (D.rawView h B x.dst d M).common) (c := ((D.rawView h B x.dst d M).physical M).c)
    R h t (D.separated h) (D.rawWitness h B x.dst d M)

include he hl in
theorem raw_exact :
    |Target.argument L p (2^l) i b v (D.rawLabel h x.src x.dst d M t.val l) -
      Target.argument L p (2^l) i b v (Target.bucket (2^l) h (R.r t))| ≤
        2 / (2:ℝ)^l + 2 / (2:ℝ)^(depth) * (x.ambiguous D h d t.val : ℝ) := by
  rw [bucket_count _ _ hl]
  exact Target.argument_charge L p i b v hl _ _ (x.exact_diff D h d R t he)

include he in
theorem prediction_exact :
    |Target.argument L p (2^l) i b v (x.prediction D h d dir α t.val l hl) -
      Target.argument L p (2^l) i b v (Target.bucket (2^l) h (R.r t))| ≤
        2 / (2:ℝ)^l + (2 / (2:ℝ)^(depth) * x.disagreements D h d dir α t.val +
          2 / (2:ℝ)^(depth) * (x.ambiguous D h d t.val : ℝ)) := by
  rw [prediction,point_count _ ((x.origin D h d).vector_ordered (x.search D h d dir α) ()) _ hl,
    bucket_count _ _ hl,← mul_add]
  exact Target.argument_charge L p i b v hl _ _
    ((abs_sub_le ..).trans (add_le_add (x.raw_diff D h d dir α t.val) (x.exact_diff D h d R t he)))

end
end IntervalSums.TurnRead.Physical.PairSample
