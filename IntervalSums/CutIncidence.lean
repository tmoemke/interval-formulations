/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutMass
public import IntervalSums.CutLifetime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a row's extra events to charged starts

Each row lists the events it ever counted incorrectly. Grouping by event
and level counts each listed event exactly once for that row, regardless
of how long it remained visible.
-/

namespace IntervalSums.CutIncidence
open Finset CutLifetime CutMass

variable {I : Type} [Fintype I]

def sets (lev : I → ℕ) (rows : I → Finset ℕ) (t v : ℕ) :=
  univ.filter fun i => lev i = t ∧ v ∈ rows i

@[simp] theorem mem_sets {lev : I → ℕ} {rows : I → Finset ℕ} {i : I} {t v : ℕ} :
    i ∈ sets lev rows t v ↔ lev i = t ∧ v ∈ rows i := by
  simp [sets]

variable [DecidableEq I] {w lev start f : I → ℕ} {k h n K : ℕ}
    {events : ℕ → Finset ℕ} {cap : ℕ → ℕ} {rows : I → Finset ℕ}

theorem incidences_eq (i : I) (hl : lev i ≤ h) (he : rows i ⊆ events (lev i)) :
    (direction start events n cap (sets lev rows)).incidences h i = (rows i).card := by
  unfold CutCharge.Direction.incidences
  rw [sum_eq_single_of_mem (lev i) (mem_range.mpr (Nat.lt_succ_of_le hl))]
  · rw [← card_filter]
    congr 1
    ext v
    change v ∈ ((events (lev i)).filter fun z => i ∈ sets lev rows (lev i) z) ↔ _
    simp only [mem_filter, mem_sets, true_and]
    exact ⟨And.right, fun hv => ⟨he hv, hv⟩⟩
  · intro t _ ht
    exact sum_eq_zero fun v _ => if_neg fun hi => ht (mem_sets.mp hi).1.symm

/-- It suffices to exhibit one cut of erroneous inclusion per listed
event. The rounding and lifetime estimates supply the price bound. -/
theorem bounds (hw : ∀ i, 1 ≤ w i) (hk : 0 < k) (hl : ∀ i, lev i ≤ h)
    (hc : ∀ t ≤ h, 0 < cap t) (hcap : ∀ t ≤ h, cap t ≤ K)
    (hn : ∀ t ≤ h, ∀ v ∈ events t, v ≤ n)
    (htests : ∀ i, f i ≤ 2 * (rows i).card)
    (hi : ∀ i, ∀ v ∈ rows i,
      v ∈ events (lev i) ∧ v < start i ∧
        ∃ j, start i ≤ j ∧ j ≤ n ∧ ordinal (events (lev i)) v j < cap (lev i) ∧
          total w lev start k h (lev i) (start i) ≤ threshold w lev start k h (lev i) v j) :
    (direction start events n cap (sets lev rows)).Bounds
      (fun i => (w i : ℝ)) lev h K (1 / (k : ℝ)) f := by
  obtain ⟨hlast, hlife⟩ := lifetime_bounds start (sets lev rows) hn hc
  apply bounds_of_integer_tests _ hw hk hl f cap hcap hlast hlife
  · intro t ht v _ i hi'
    obtain ⟨rfl, hrow⟩ := mem_sets.mp hi'
    obtain ⟨_, hv, j, hj, hjn, ho, hr⟩ := hi i v hrow
    exact ⟨rfl, hv, j, hj, (live_through _ (hv.le.trans hj) hjn (hc _ ht)).mpr ho, hr⟩
  · intro i
    rw [incidences_eq i (hl i) (fun v hv => (hi i v hv).1)]
    exact htests i

end IntervalSums.CutIncidence
