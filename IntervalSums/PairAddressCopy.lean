/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairAddressUnary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted copying at a physical split

With the outgoing slot scores fixed, replacing the copied part of the
parent list by the two child lists preserves its scaled expected score.
A child of weight zero makes no contribution, for every padding score.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.PairAddress
open Classical Flow
noncomputable section

variable {n H d q t l : ℕ} {A S J D X I : Type} {P : Instance n A S J D}
    {s a b : Ordinary.State n H d S} (R : PairAddress P X) [Fintype D]
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ j, Nonempty (I ↪ Child q t l j)]

def weight (s : Ordinary.State n H d S) := R.total s.lo.val (s.hi.val+1)

theorem weight_split (e : Split s a b) : R.weight s = R.weight a + R.weight b := by
  unfold weight
  rw [e.left,e.mid,e.right]
  exact R.total_split _ _ _ e.lower e.upper

theorem copied_score (e : Split s a b) (g : Place q t l → ℝ) :
    R.weight s * (Sample.selections (Child q t l) I (R.names s b)).avg
      (fun p => (Law.uniform I).avg (fun i => g (p i))) =
      R.weight a * (Law.uniform (Child q t l false)).avg (fun i => g ⟨false,i⟩) +
      R.weight b * (Law.uniform (Child q t l true)).avg (fun i => g ⟨true,i⟩) := by
  rw [Sample.copied_score (Child q t l) (R.names_normal e)]
  unfold weight names
  rw [R.μ_weighted _ _ _ e.lower e.upper,e.left,e.mid,e.right]

theorem copied_unary (s : Ordinary.State n H d S) (g : Place q t l → ℝ) :
    R.weight s * (Sample.selections (Child q t l) I (Law.pure false)).avg
      (fun p => (Law.uniform I).avg (fun i => g (p i))) =
      R.weight s * (Law.uniform (Child q t l false)).avg (fun i => g ⟨false,i⟩) := by
  have hn : (Law.pure false).Normal := by simp [Law.Normal]
  rw [Sample.copied_score (Child q t l) hn,Law.pure_avg]

end
end IntervalSums.Upper.NamedKey.GridFit.PairAddress
