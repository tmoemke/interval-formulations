/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From generated candidates to the physical row count
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band Comparison.Pivot Upper
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {a s P k b : ℕ}

theorem visible_card (a s b U : ℕ) (K : Key a) :
    (visible (perfect a) s b U K).card ≤
    (Enumerate.Walks.codes (perfect a).size (walks s b) (picks s b)).entries.length *
      (Fintype.card (Comparison.Code (Comparison.steps U)))^(walks s b) := by
  letI := Enumerate.Walks.equality (perfect a).size (walks s b) (Comparison.steps U)
  let R := walks s b
  let v := picks s b
  let T := Comparison.steps U
  let h := Nat.clog 2 U
  let q := (perfect a).size
  let B := (Fintype.card (Comparison.Code T))^R
  have hc : (Enumerate.Walks.shapes q R v).card ≤
      (Enumerate.Walks.codes q R v).entries.length := by
    exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]))
  rw [← Enumerate.Walks.restricted_eq,Enumerate.Walks.restricted]
  apply (card_filter_le _ _).trans
  unfold Enumerate.Walks.sparse
  apply (card_biUnion_le ..).trans
  refine (sum_le_card_nsmul _ _ B ?_).trans ?_
  · intro l hl
    rw [Enumerate.Walks.shapes_eq] at hl
    apply card_image_le.trans
    rw [card_univ]
    exact choices (Comparison.Batch.Budget.mem_sparseShapes.mp hl).1
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

theorem descriptor_card (c : Cell) (K : Key a) {D d f u : ℕ}
    (hs : ((perfect a).kept K).card ≤ u) (hu : 0 < u)
    (hD : 0 < D) (hb : 2^a ≤ u*2^b) :
    Nat.card (Data a D d f c K) ≤ (codes a D u b).entries.length := by
  letI := equality c K D d f
  letI := alphabet c K D d f u b hs hu hD hb
  rw [Nat.card_eq_fintype_card,← card_univ]
  have hw : (univ : Finset (Data a D d f c K)) ⊆ (items c K D d f u b).toFinset :=
    fun e _ => List.mem_toFinset.mpr (items_complete c K hs hu hD hb e)
  exact (card_le_card hw).trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))

theorem key_card (q s : ℕ) :
    Fintype.card (Enumerate.Keys.Key q s) ≤ (Enumerate.rows (q+1) s).entries.length := by
  rw [Enumeration.length]
  exact Fintype.card_le_of_surjective Enumerate.Keys.decode Enumerate.Keys.complete

theorem rows_candidates (c : Cell) (a D d f s b U u : ℕ)
    (hs : ∀ K : Key a, K.card ≤ s → ((perfect a).kept K).card ≤ u)
    (hu : 0 < u) (hD : 0 < D) (hb : 2^a ≤ u*2^b) :
    Nat.card (Row a D d f c.real s b U) ≤
    (Enumerate.rows ((perfect a).size+1) s).entries.length *
      (codes a D u b).entries.length *
      (Enumerate.Walks.codes (perfect a).size (walks s b) (picks s b)).entries.length *
      (Fintype.card (Comparison.Code (Comparison.steps U)))^(walks s b) := by
  letI : ∀ K : Enumerate.Keys.Key (perfect a).size s, Fintype
      (Data a D d f c K.val) :=
    fun K => alphabet c K.val D d f u b (hs K.val K.property) hu hD hb
  let C := (codes a D u b).entries.length
  let L := (Enumerate.Walks.codes (perfect a).size (walks s b) (picks s b)).entries.length
  let A := (Fintype.card (Comparison.Code (Comparison.steps U)))^(walks s b)
  rw [Row,Nat.card_sigma]
  refine (sum_le_card_nsmul _ _ (C * (L*A)) ?_).trans ?_
  · intro K _
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ↥(visible _ _ _ _ _)),Fintype.card_coe]
    exact Nat.mul_le_mul (descriptor_card c K.val (hs K.val K.property) hu hD hb)
      (visible_card a s b U K.val)
  rw [card_univ,smul_eq_mul,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (key_card _ _)))

theorem physical_le (c : Cell) (B : Allocation a) (P k d f : ℕ) :
    Nat.card (B.PhysicalRow P k ⟨d,f,c.real⟩) ≤
      proposalCount a (D P k) B.selected B.excess (U P k) := by
  by_cases hs : B.selected = 0
  · rw [proposalCount,if_pos hs]
    letI := (Witness.header a (D P k) d f c.real).empty_rows B (perfect a) hs
    have hc := Nat.card_le_card_of_injective
      (fun _ : B.PhysicalRow P k ⟨d,f,c.real⟩ => ()) (fun _ _ _ => Subsingleton.elim _ _)
    rwa [Nat.card_unique (α := Unit)] at hc
  rw [proposalCount,if_neg hs]
  have h := perfect_scale B (Nat.pos_of_ne_zero hs)
  exact rows_candidates c a (D P k) d f B.selected B.excess (U P k) B.pivots
    (fun K hk => (perfect a).kept_bound K h.height hk h.pos h.enough)
    (h.pos.trans_le B.selected_le) (by unfold D; omega) (B.covered h.pos)

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
