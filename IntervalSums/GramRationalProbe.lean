/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalSmall
public import IntervalSums.GramRationalGateBits
public import IntervalSums.ComparisonCode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the physical record checks

The explicit enumeration visits monotone lists only. A transcript
may contain arbitrary answers, but every recorded prefix has a bounded
length even when the comparison walk followed false answers.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational
open Finset Comparison.Pivot.Band Comparison.Pivot Comparison.Batch Enumerate

variable {a D d f U s b : ℕ}

theorem list_visits (a r : ℕ) :
    (Enumerate.rows ((perfect a).size+1) r).visits ≤
      (1 + 3*2^a*r) * 2^(r+2^a) := by
  rw [perfect_size,Nat.sub_add_cancel (Nat.two_pow_pos a)]
  apply (rows_bound (Nat.two_pow_pos a) r).trans
  apply Nat.mul_le_mul_left
  simpa using ListCode.card_le (b:=0) r (by simp : 2^a ≤ 2^a*2^0)

theorem panel_visits (u : Marking a D d f) (c : Cell) :
    (Enumerate.rows ((perfect a).size+1) (Panel.sites u c).card).visits ≤
      (1 + 3*2^a*8) * 2^(8+2^a) := by
  have hc : (Panel.sites u c).card ≤ 8 :=
    (card_eq (Panel.sites_eq u c)).trans_le (u.sites_bound c.real)
  apply (list_visits ..).trans
  gcongr

theorem transcript_visits (c : Cell) (u : Row a D d f c.real s b U) :
    (Enumerate.rows ((perfect a).size+1) (Transcript.sites c u).card).visits ≤
      (1 + 3*2^a*(4*2^a)) * 2^(4*2^a+2^a) := by
  have hc : (Transcript.sites c u).card ≤ 4*2^a := by
    refine (card_eq (Transcript.sites_eq c u)).trans_le (u.sites_bound.trans ?_)
    apply Nat.mul_le_mul_left
    exact (card_le_univ _).trans (by rw [Fintype.card_fin,perfect_size]; exact Nat.sub_le ..)
  apply (list_visits ..).trans
  gcongr

theorem probe_bound (c : Cell) (u : Row a D d f c.real s b U) (hu : 1 < U)
    (l : Budget.Name (perfect a).size (walks s b) × Comparison.Slot (Comparison.steps U))
    (q : Comparison.Probe (Comparison.steps U)) (y : Comparison.Reply)
    (h : u.2.2.val l = some (q,y)) : Comparison.index q ≤ 2*U := by
  classical
  have hm := (mem_filter.mp u.2.2.property).1
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hm
  obtain ⟨r,_,he⟩ := mem_image.mp hv
  rw [← he,Budget.assemble] at h
  split at h
  · next hl =>
    have hx := (r ⟨l.1,hl⟩).property
    simp only [Comparison.requests, Finset.mem_image] at hx
    obtain ⟨w,_,hw⟩ := hx
    rw [← hw] at h
    exact (Comparison.enumeration hu).2 w l.2 q y h
  contradiction

theorem slots (a U : ℕ) :
    Fintype.card (Budget.Name (perfect a).size (walks (2^a) 0) ×
      Comparison.Slot (Comparison.steps U)) ≤ 2^a * (2^a*4) * (3*Comparison.steps U+1) := by
  simp only [Budget.Name,walks,Fintype.card_prod,Fintype.card_fin,
    Comparison.slots_card,perfect_size]
  norm_num

end IntervalSums.Anchor.Subdivision.Slice.Rational
