/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandDescriptors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Charging an incidence in at most one cell

A cut matters for a cell only if two possible raw positions in that
cell can give different answers. This test is local to the cell. The
sets of such cuts are disjoint between the cells of a descriptor, even
when consecutive ranges have a common endpoint.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells
open Classical Finset Anchor.Search Requests
noncomputable section

variable {m d : ℕ} {x : Requests} {Z I : Type} (G : Cells Z m d)
    (α r : I → ℝ)

def changes (c : Z) (v : ℝ) :=
  ∃ y z, G.V c y ≤ v ∧ v < G.V c z

def charges (c : Z) (i : I) := if G.changes c (r i) then α i else 0

theorem excludes {c e : Z} {v : ℝ} (h : G.precedes c e) (hc : G.changes c v) :
    ¬ G.changes e v := by
  obtain ⟨_,z,_,hz⟩ := hc
  rintro ⟨y,_,hy,_⟩
  exact hz.not_ge ((h.2 z y).trans hy)

variable [Fintype I]

theorem same_mismatch (c : Z) (y z : Number d) :
    mismatch α r (G.V c y) (G.V c z) = mismatch (G.charges α r c) r (G.V c y) (G.V c z) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : G.changes c (r i)
  · simp only [charges,if_pos h]
  have he : G.V c y ≤ r i ↔ G.V c z ≤ r i :=
    ⟨fun hy => le_of_not_gt fun hz => h ⟨y,z,hy,hz⟩,
     fun hz => le_of_not_gt fun hy => h ⟨z,y,hz,hy⟩⟩
  rw [if_pos he,if_pos he]

variable [Nonempty Z] (A : Admission x Z) (u : G.Descriptor A univ)

def used := univ.image (G.name A univ u)

theorem charges_le :
    (∑ c ∈ G.used A u, Grid.total (G.charges α r c)) ≤ Grid.total α := by
  unfold Grid.total
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases h : ∃ c ∈ G.used A u, G.changes c (r i)
  · obtain ⟨c,hc,h⟩ := h
    rw [sum_eq_single_of_mem c hc]
    · simp [charges,h]
    intro e he hne
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    obtain ⟨k,_,rfl⟩ := mem_image.mp hc
    have hc' := G.names_compatible A u (x.subset_kept _ (mem_univ k))
      (x.subset_kept _ (mem_univ j))
    have no : ¬ G.changes (G.name A univ u j) (r i) := by
      rcases hc' with heq|hp|hp
      · exact (hne heq.symm).elim
      · exact G.excludes hp h
      · exact fun hh => G.excludes hp hh h
    simp [charges,no]
  push Not at h
  exact (sum_eq_zero (fun c hc => by simp [charges,h c hc])).le.trans (abs_nonneg _)

end
end IntervalSums.Comparison.Pivot.Band.Cells
