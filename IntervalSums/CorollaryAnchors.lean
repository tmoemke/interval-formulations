/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryExact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An auxiliary coordinate measure for sparse anchor sets

At each height choose one incident query for each anchor position.
Unit weights on the resulting queries keep the mass at most the
number of distinct positions. At every tested cut a representative
of unit weight forces a large coordinate increment.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions RankData Anchor Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H A : ℕ} {I : Type} [Fintype I] (q : I → Query n) (L : Levels I H)

def endpointPos (j : I × Bool) : ℕ :=
  if j.2 then (q j.1).b.val else (q j.1).a.val

def anchorSet (h : ℕ) :=
  (univ.filter fun j : I × Bool => L.height j.1 = h).image (endpointPos q)

def HeightCap (A : ℕ) := ∀ h, (anchorSet q L h).card ≤ A

theorem anchorSet_mem {h : ℕ} (j : I × Bool) (hj : L.height j.1 = h) :
    endpointPos q j ∈ anchorSet q L h :=
  mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

namespace HeightCap

theorem automatic : HeightCap q L (min (n+1) (2 * Fintype.card I)) := by
  intro h
  refine le_min ?_ (card_image_le.trans ?_)
  · have hs : anchorSet q L h ⊆ range (n+1) := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      rw [mem_range]
      unfold endpointPos
      split <;> exact Fin.isLt _
    exact (card_le_card hs).trans_eq (card_range _)
  exact (card_filter_le _ _).trans_eq (by
    rw [card_univ,Fintype.card_prod,Fintype.card_bool,mul_comm])

theorem prescribed (B : Finset (Fin (n+1)))
    (hb : ∀ i, (q i).a ∈ B ∧ (q i).b ∈ B) : HeightCap q L B.card := by
  intro h
  have hs : anchorSet q L h ⊆ B.image Fin.val := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    apply mem_image.mpr
    unfold endpointPos
    split
    · exact ⟨_,(hb _).2,rfl⟩
    exact ⟨_,(hb _).1,rfl⟩
  exact (card_le_card hs).trans card_image_le

variable (h : ℕ)

def incident (u : anchorSet q L h) : I × Bool :=
  (mem_image.mp u.property).choose

theorem incident_spec (u : anchorSet q L h) :
    L.height (incident q L h u).1 = h ∧ endpointPos q (incident q L h u) = u.val :=
  ⟨(mem_filter.mp (mem_image.mp u.property).choose_spec.1).2,
    (mem_image.mp u.property).choose_spec.2⟩

def representatives := (anchorSet q L h).attach.image (fun u => (incident q L h u).1)

def auxiliary (i : I) := if i ∈ representatives q L (L.height i) then (1:ℝ) else 0

theorem nonneg (i : I) : 0 ≤ auxiliary q L i := by
  unfold auxiliary
  split <;> simp

def coords : Heights n I H := ⟨q,L,auxiliary q L,nonneg q L,true⟩

theorem mass_le (ha : HeightCap q L A) : (coords q L).mass h ≤ A := by
  have hc : (representatives q L h).card ≤ A :=
    card_image_le.trans (by rw [card_attach]; exact ha h)
  refine le_trans (b := ∑ i ∈ representatives q L h, (1:ℝ)) ?_ ?_
  · unfold Heights.mass
    rw [← sum_filter]
    unfold coords
    dsimp only
    have hu (i : I) (hi : i ∈ univ.filter (fun i => L.height i = h)) :
        auxiliary q L i = if i ∈ representatives q L h then 1 else 0 := by
      rw [auxiliary,(mem_filter.mp hi).2]
    rw [sum_congr rfl hu,← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ _ => zero_le_one)
  simpa using Nat.cast_le (α := ℝ) |>.mpr hc

theorem unit_weight (u : anchorSet q L h) :
    (coords q L).weight h (incident q L h u) = 1 := by
  have hs := (incident_spec q L h u).1
  change (if L.height _ = h then auxiliary q L _ else _) = _
  rw [if_pos hs,auxiliary,hs]
  exact if_pos (mem_image.mpr ⟨u,mem_attach _ _,rfl⟩)

theorem entire_wide (ha : HeightCap q L A) (hn : 0 < n) (u : anchorSet q L h)
    {c : Anchor.Cell} (he : c.Entire ((coords q L).T h) u.val) :
    1 < c.width ∧ (n:ℝ) < 2 * A * c.width := by
  let d := coords q L
  let j := incident q L h u
  have hh : c.Entire (d.T h) (d.anchor j) := by
    change c.Entire (d.T h) (endpointPos q j)
    rw [(incident_spec q L h u).2]
    exact he
  have hx : 1 ≤ Grid.total (d.weight h) := by
    refine le_trans ?_ (single_le_sum (f := fun z => |d.weight h z|)
      (fun z _ => abs_nonneg _) (mem_univ j))
    change 1 ≤ |d.weight h j|
    rw [show d.weight h j = 1 from unit_weight q L h u,abs_one]
  rw [d.total] at hx
  have hs := d.tied_weight h hn rfl (by linarith) c
  have hg : (1:ℝ) ≤ d.mass h * c.width / n := by
    refine le_trans ?_ ((single_le_sum
      (f := fun z => if c.Entire (d.T h) (d.anchor z) then |d.weight h z| else 0)
      (fun z _ => ite_nonneg (abs_nonneg _) le_rfl) (mem_univ j)).trans hs)
    rw [if_pos hh,show d.weight h j = 1 from unit_weight q L h u,abs_one]
  rw [le_div_iff₀ (by positivity),one_mul] at hg
  have ht := hg.trans (mul_le_mul_of_nonneg_right (mass_le q L h ha) c.nonneg)
  exact ⟨he.wide (d.separated h),by linarith [Nat.cast_pos (α := ℝ) |>.mpr hn]⟩

end HeightCap
end
end IntervalSums.TurnRead.Physical
