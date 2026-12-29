/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandDescriptors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating the marks in a full cell

On the full request, the in-order ranks form a permutation. A cell
that occurs and whose block lies within the tree therefore has exactly
one mark at every rank of the block.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells
open Classical Finset Anchor.Search Requests
noncomputable section

variable {m d : ℕ} {x : Requests} {Z : Type} [Nonempty Z]
    (G : Cells Z m d) (A : Admission x Z) (u : G.Descriptor A univ) (c : Z)
    (hc : c ∈ univ.image (G.name A univ u)) (he : G.first c + G.n c ≤ x.size)

private theorem rank_injective (x : Requests) {i j : Fin x.size}
    (h : x.orderAt 0 i = x.orderAt 0 j) : i = j :=
  Fin.ext (index_injective x (Nat.zero_le _) (by simp) (Nat.zero_le _) (by simp) h)

include hc he in
private theorem mark_exists (i : Fin (G.n c)) :
    ∃ j : Fin x.size, G.name A univ u j = c ∧ x.orderAt 0 j = G.first c + i.val := by
  let rank (j : Fin x.size) : Fin x.size :=
    ⟨x.orderAt 0 j, x.orderAt_lt (Nat.zero_le _) (by simp)⟩
  have inj : Function.Injective rank :=
    fun _ _ h => rank_injective x (congrArg Fin.val h)
  have hlt : G.first c + i.val < G.first c + G.n c := Nat.add_lt_add_left i.isLt _
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj ⟨G.first c + i.val,hlt.trans_le he⟩
  have h : x.orderAt 0 j = G.first c + i.val := congrArg Fin.val hj
  obtain ⟨k,hk,hkc⟩ := mem_image.mp hc
  refine ⟨j,(G.name_iff A u (x.subset_kept _ hk) hkc
    (x.subset_kept _ (mem_univ j))).mpr ?_,h⟩
  rw [h]
  exact ⟨Nat.le_add_right _ _,hlt⟩

def enumerate : Fin (G.n c) ↪ Fin x.size where
  toFun i := (G.mark_exists A u c hc he i).choose
  inj' := by
    intro i j h
    have hi := (G.mark_exists A u c hc he i).choose_spec.2
    have hj := (G.mark_exists A u c hc he j).choose_spec.2
    have hr := congrArg (fun k : Fin x.size => x.orderAt 0 k) h
    exact Fin.ext (Nat.add_left_cancel (hi.symm.trans (hr.trans hj)))

theorem enumerate_name (i : Fin (G.n c)) :
    G.name A univ u (G.enumerate A u c hc he i) = c :=
  (G.mark_exists A u c hc he i).choose_spec.1

theorem enumerate_rank (i : Fin (G.n c)) :
    x.orderAt 0 (G.enumerate A u c hc he i) = G.first c + i.val :=
  (G.mark_exists A u c hc he i).choose_spec.2

theorem enumerate_all (j : Fin x.size) (hj : G.name A univ u j = c) :
    ∃ i, G.enumerate A u c hc he i = j := by
  have h := G.name_contains A u (x.subset_kept univ (mem_univ j))
  rw [hj,contains] at h
  refine ⟨⟨x.orderAt 0 j - G.first c, by omega⟩,rank_injective x ?_⟩
  rw [G.enumerate_rank]
  exact Nat.add_sub_of_le h.1

theorem sum_cell (f : Fin x.size → ℝ) :
    (∑ i, f (G.enumerate A u c hc he i)) = ∑ j with G.name A univ u j = c, f j := by
  apply sum_bij (fun i _ => G.enumerate A u c hc he i)
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,G.enumerate_name A u c hc he i⟩
  · exact fun _ _ _ _ h => (G.enumerate A u c hc he).injective h
  · intro j hj
    obtain ⟨i,hi⟩ := G.enumerate_all A u c hc he j (mem_filter.mp hj).2
    exact ⟨i,mem_univ _,hi⟩
  · exact fun _ _ => rfl

end
end IntervalSums.Comparison.Pivot.Band.Cells
