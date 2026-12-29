/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalGate
public import IntervalSums.GramRawReader
public import IntervalSums.EnumerateRows
public import IntervalSums.EnumerateTurnData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable monotone boundary counts for a rational subdivision

Order is preserved when the boundary set is cast into the reals.
The state space is enumerated by extending monotone lists, with no
enumeration of unrestricted functions as an intermediate step.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational
open Finset Comparison.Pivot.Band
variable {n : ℕ} {S : Finset ℚ} {S' : Finset ℝ}

abbrev Guess (n : ℕ) (S : Finset ℚ) := ListCode.Lists S.card (n+1)

def threshold (v : Guess n S) (r : ℚ) : ℕ :=
  if h : r ∈ S then (v.val ((S.orderIsoOfFin rfl).symm ⟨r,h⟩)).val else 0

def consistent (v : Guess n S) (j : ℕ) (t : ℚ) :=
  ∀ r ∈ S, t < r ↔ j < threshold v r

instance (v : Guess n S) (j : ℕ) (t : ℚ) : Decidable (consistent v j t) := by
  unfold consistent
  infer_instance

def readCell (v : Guess n S) (c : Cell) :=
  Ico (threshold v c.lo) (threshold v (c.lo+c.width))

def edges (c : Cell) : Finset ℚ := {c.lo,c.lo+c.width}

theorem edges_eq (c : Cell) :
    (edges c).image (fun t : ℚ => (t:ℝ)) = Slice.edges c.real := by
  simp [edges,Slice.edges,Cell.real]

def endpoints (c : Cell) (p : List Bool) :=
  edges (follow c p) ∪ edges (follow c p.dropLast)

theorem endpoints_eq (c : Cell) (p : List Bool) :
    (endpoints c p).image (fun t : ℚ => (t:ℝ)) =
      Slice.edges (Subdivision.follow c.real p) ∪ Slice.edges (Subdivision.follow c.real p.dropLast) := by
  rw [endpoints,image_union,edges_eq,edges_eq,follow_eq,follow_eq]

variable (hS : S.image (fun r : ℚ => (r:ℝ)) = S') {v : Guess n S} {w : Slice.Guess n S'}
    (hv : HEq v w)

include hS in
theorem card_eq : S.card = S'.card := by
  subst S'
  exact (card_image_of_injective S (Rat.cast_injective (α := ℝ))).symm

include hS hv in
theorem threshold_eq (r : ℚ) :
    threshold v r = Slice.threshold w r := by
  have hc := card_eq hS
  have hm : (r:ℝ) ∈ S' ↔ r ∈ S := by
    simp [← hS]
  by_cases hr : r ∈ S
  · rw [threshold,dif_pos hr,Slice.threshold,dif_pos (hm.mpr hr)]
    have he : (fun i => (S.orderEmbOfFin rfl i:ℝ)) = ⇑(S'.orderEmbOfFin hc.symm) := by
      apply orderEmbOfFin_unique
      · intro i
        rw [← hS]
        exact mem_image_of_mem _ (S.orderEmbOfFin_mem rfl i)
      · exact fun _ _ h => (Rat.cast_lt (K:=ℝ)).mpr ((S.orderEmbOfFin rfl).strictMono h)
    let i := (S.orderIsoOfFin rfl).symm ⟨r,hr⟩
    let j := (S'.orderIsoOfFin rfl).symm ⟨r,hm.mpr hr⟩
    have hij : i.val = j.val := by
      have hi : S.orderEmbOfFin rfl i = r :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨r,hr⟩)
      have hj : S'.orderEmbOfFin rfl j = (r:ℝ) :=
        congrArg Subtype.val ((S'.orderIsoOfFin rfl).apply_symm_apply ⟨r,hm.mpr hr⟩)
      apply (orderEmbOfFin_eq_orderEmbOfFin_iff (h := hc.symm) (h' := rfl)).mp
      rw [← he,hj]
      exact congrArg (fun t : ℚ => (t:ℝ)) hi
    exact congr_values hc hv i j hij
  rw [threshold,dif_neg hr,Slice.threshold,dif_neg (mt hm.mp hr)]
where
  congr_values {a b : ℕ} {u : ListCode.Lists a (n+1)} {v : ListCode.Lists b (n+1)}
      (h : a = b) (hu : HEq u v) (i : Fin a) (j : Fin b) (he : i.val = j.val) :
      (u.val i).val = (v.val j).val := by
    subst b
    rw [eq_of_heq hu,Fin.ext he]

include hS hv in
theorem consistent_eq (j : ℕ) (t : ℚ) :
    consistent v j t ↔ Slice.consistent w j t := by
  constructor
  · intro h r hr
    rw [← hS] at hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    rw [← threshold_eq hS hv,Rat.cast_lt]
    exact h q hq
  intro h q hq
  rw [threshold_eq hS hv,← Rat.cast_lt (K:=ℝ)]
  apply h
  rw [← hS]
  exact mem_image_of_mem _ hq

include hS hv in
theorem readCell_eq (c : Cell) :
    readCell v c = Slice.readCell w c.real := by
  simp only [readCell,Slice.readCell,threshold_eq hS hv,Cell.real,Rat.cast_add]

end IntervalSums.Anchor.Subdivision.Slice.Rational
