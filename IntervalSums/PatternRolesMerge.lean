/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesExperiment
public import IntervalSums.SourceOrigin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Packing a different physical source at each grid coordinate

An individual layer already contains a cell for every source. We can
select a different layer at each cell and assemble one new layer,
using precisely the selected header and row at that cell.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Labels.Multi Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e P : ℕ} {Ω Z : Type} {H : PhysicalHeaders m} {i : Source m}

private structure Data (C X Ω Z : Type) where
  row : Ω → Option C → ℝ
  nonneg : ∀ ω c, 0 ≤ row ω c
  read : Z → Reading row X
  rest : ∀ z, Input (read z).R.ord (read z).R.allows

private def Data.fromCell (a : CellRead P Ω Z H i) :
    Data (Row (family m) H P i) (LocalData.Request i) Ω Z :=
  ⟨a.data.row,a.data.nonneg,a.read,a.rest⟩

private def Data.cell (a : Data (Row (family m) H P i) (LocalData.Request i) Ω Z) :
    CellRead P Ω Z H i := ⟨⟨a.row,a.nonneg⟩,a.read,a.rest⟩

private def Data.cast {C C' X : Type} (a : Data C X Ω Z) (he : C = C') :
    Data C' X Ω Z := he ▸ a

private theorem Data.row_heq {C C' X : Type} (a : Data C X Ω Z) (he : C = C') :
    HEq (a.cast he).row a.row := by cases he; rfl

private theorem Data.weight {C C' X : Type} (a : Data C X Ω Z) (he : C = C') (z : Z) :
    ((a.cast he).read z).weight = (a.read z).weight := by cases he; rfl

private theorem Data.value {C C' X : Type} (a : Data C X Ω Z) (he : C = C') (z : Z) :
    ((a.cast he).read z).value = (a.read z).value := by cases he; rfl

private theorem Data.fits {C C' X : Type} (a : Data C X Ω Z) (he : C = C') (z : Z) :
    ((a.cast he).read z).R.ord = (a.read z).R.ord ∧
    ((a.cast he).read z).R.allows = (a.read z).R.allows := by cases he; exact ⟨rfl,rfl⟩

variable (f : Source m → Layer m P Ω Z)

def headers : PhysicalHeaders m where
  up k t := (f ⟨k,.inl t⟩).H.up k t
  verify k t := (f ⟨k,.inr (.inl t)⟩).H.verify k t
  grid k t l := (f ⟨k,.inr (.inr (t,l))⟩).H.grid k t l

theorem headers_at (i : Source m) :
    RawRole.header (headers f) i.2 = RawRole.header (f i).H i.2 := by
  rcases i with ⟨k,t|t|⟨t,l⟩⟩ <;> rfl

private theorem row_eq (i : Source m) :
    Row (family m) (f i).H P i = Row (family m) (headers f) P i := by
  unfold Row
  rw [headers_at]

def merge : Layer m P Ω Z where
  H := headers f
  atCell i := Data.cell ((Data.fromCell ((f i).atCell i)).cast (row_eq f i))

/-- Reassembling the headers only changes the type used to name each row. -/
theorem merge_row (i : Source m) :
    HEq ((merge f).atCell i).data.row (((f i).atCell i).data.row) :=
  Data.row_heq (Data.fromCell ((f i).atCell i)) (row_eq f i)

theorem merge_weight (i : Source m) (z : Z) :
    (((merge f).atCell i).read z).weight = (((f i).atCell i).read z).weight :=
  Data.weight (Data.fromCell ((f i).atCell i)) (row_eq f i) z

theorem merge_value (i : Source m) (z : Z) :
    (((merge f).atCell i).read z).value = (((f i).atCell i).read z).value :=
  Data.value (Data.fromCell ((f i).atCell i)) (row_eq f i) z

theorem merge_fits {q t l : ℕ} (i : Source m)
    (h : ((f i).atCell i).Fits q t l) : ((merge f).atCell i).Fits q t l := by
  intro z
  have he : (((merge f).atCell i).read z).R.ord = (((f i).atCell i).read z).R.ord ∧
      (((merge f).atCell i).read z).R.allows = (((f i).atCell i).read z).R.allows :=
    Data.fits (Data.fromCell ((f i).atCell i)) (row_eq f i) z
  rw [he.1,he.2]
  exact h z

variable {R : Type} (ix : R ↪ Fin e × Source m) (focus : R → Layer m P Ω Z)
    (background : Fin e → Layer m P Ω Z)

def pick (b : Fin e) (i : Source m) : Layer m P Ω Z :=
  put (D := fun _ => Layer m P Ω Z) ix focus (fun z => background z.1) (b,i)

theorem pick_at (j : R) : pick ix focus background (ix j).1 (ix j).2 = focus j :=
  put_at (D := fun _ => Layer m P Ω Z) ix focus (fun z => background z.1) j

theorem pick_other (b : Fin e) (i : Source m) (h : ∀ j, ix j ≠ (b,i)) :
    pick ix focus background b i = background b :=
  put_other (D := fun _ => Layer m P Ω Z) ix focus (fun z => background z.1) (b,i) h

def fill (b : Fin e) : Layer m P Ω Z := merge (pick ix focus background b)

theorem fill_fits (j : R) {q t l : ℕ} (h : ((focus j).atCell (ix j).2).Fits q t l) :
    ((fill ix focus background (ix j).1).atCell (ix j).2).Fits q t l := by
  apply merge_fits
  rw [pick_at]
  exact h

theorem fill_value (j : R) (z : Z) :
    (((fill ix focus background (ix j).1).atCell (ix j).2).read z).value =
    (((focus j).atCell (ix j).2).read z).value := by
  rw [fill,merge_value,pick_at]

theorem fill_other (b : Fin e) (i : Source m) (h : ∀ j, ix j ≠ (b,i)) (z : Z) :
    (((fill ix focus background b).atCell i).read z).weight =
      (((background b).atCell i).read z).weight ∧
    (((fill ix focus background b).atCell i).read z).value =
      (((background b).atCell i).read z).value := by
  rw [fill,merge_value,merge_weight,pick_other _ _ _ _ _ h]
  exact ⟨rfl,rfl⟩

/-- Grid-only cells have unit weight. Installing them over other
unit-weight cells does not change the mass of any verification test. -/
theorem fill_weight
    (hw : ∀ j z ω, (((focus j).atCell (ix j).2).read z).weight ω = 1)
    (hb : ∀ j z ω, (((background (ix j).1).atCell (ix j).2).read z).weight ω = 1)
    (b : Fin e) (z : Z) (ω : Ω) :
    (fill ix focus background b).weight z ω = (background b).weight z ω := by
  apply Finset.prod_congr rfl
  intro i _
  rw [fill,merge_weight]
  by_cases h : ∃ j, ix j = (b,i)
  · obtain ⟨j,hj⟩ := h
    have hc := (hw j z ω).trans (hb j z ω).symm
    rw [hj] at hc
    have hp := pick_at ix focus background j
    rw [hj] at hp
    rw [show pick ix focus background b i = focus j from hp]
    exact hc
  · rw [pick_other _ _ _ _ _ (fun j hj => h ⟨j,hj⟩)]

end
end IntervalSums.Upper.NamedKey.PatternRoles
