/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonQuantile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restricting the error estimate to one group of marks

A group owns an interval of global bin numbers. Intersect the effect
of the inherited bounds with the group's bin interval by saturating
all coordinates at its endpoints. A bound inherited from an earlier
group or a later group turns into an outer endpoint, so it incurs no
risk in this group's estimate.
-/

namespace IntervalSums.Comparison.Clipped
noncomputable section

variable {d m U n : ℕ} {hU : 0 < U} {B : Bins d m} {t : Seed U hU}

/-- Convert a global bin to a local bin in the interval starting at o.
The interval has m+1 bins and zero-based local coordinates. -/
def localBin (o m j : ℕ) := min m (j - o)

theorem localBin_clip {o l h j : ℕ} (hj : j ≤ m) :
    localBin o m (max l (min h (o+j))) =
      max (localBin o m l) (min (localBin o m h) j) := by
  unfold localBin
  omega

/-- Only inherited bounds strictly inside the group require a coupling
to an earlier pivot of this group. No group independence is required. -/
def of_global (o : ℕ) (low high depth guess : Fin n → ℕ) (w : Fin n → Number d → ℝ)
    (pos : ∀ i y, 0 ≤ w i y) (range : ∀ i, low i ≤ high i)
    (left : ∀ i, low i ≤ o ∨ ∃ j, depth j < depth i ∧ low i = guess j ∧
      Nonempty (Coupling (w j) (w i)))
    (right : ∀ i, o+m ≤ high i ∨ ∃ j, depth j < depth i ∧ high i = guess j ∧
      Nonempty (Coupling (w i) (w j)))
    (clip : ∀ i y, 0 < w i y → t ∉ B.bad hU y →
      guess i = max (low i) (min (high i) (o+B.bin y))) :
    Clipped B t n where
  low i := localBin o m (low i)
  high i := localBin o m (high i)
  depth := depth
  guess i := localBin o m (guess i)
  w := w
  pos := pos
  range i := by
    have := range i
    unfold localBin
    omega
  left i := by
    rcases left i with h|⟨j,hj,he,hc⟩
    · exact Or.inl (by unfold localBin; omega)
    exact Or.inr ⟨j,hj,congrArg (localBin o m) he,hc⟩
  right i := by
    rcases right i with h|⟨j,hj,he,hc⟩
    · exact Or.inl (by unfold localBin; omega)
    exact Or.inr ⟨j,hj,congrArg (localBin o m) he,hc⟩
  clip i y hp ht := by rw [clip i y hp ht,localBin_clip (B.bin_le y)]

end
end IntervalSums.Comparison.Clipped
