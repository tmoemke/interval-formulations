/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalBundle
public import IntervalSums.PairRealization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Installing physical sources in a catalogue

A layer fixes a row at every source. Its readings and tests may vary
with a context, even though its underlying records stay fixed. A gate
allows the ordinary tuple or header to be absent on some words.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {m P n r e q t l : ℕ} {Ω Z : Type} {H : PhysicalHeaders m} {i : Source m}

structure CellRead (P : ℕ) (Ω Z : Type) (H : PhysicalHeaders m) (i : Source m) where
  data : Holder m P Ω H i
  read : Z → Reading data.row (LocalData.Request i)
  rest : ∀ z, Input (read z).R.ord (read z).R.allows

def CellRead.blank (H : PhysicalHeaders m) (i : Source m) : CellRead P Ω Z H i :=
  ⟨Holder.blank H i,fun _ => Holder.readBlank H i,fun _ => Holder.inputBlank H i⟩

def CellRead.Fits (A : CellRead P Ω Z H i) (q t l : ℕ) :=
  ∀ z, (∀ j k, (perfect (m-i.1.val/2)).leftOf j k → (A.read z).R.ord j k) ∧
    ∀ K, K.card ≤ min (q / 2^l) (capacity q t l) → (A.read z).R.allows K

structure Layer (m P : ℕ) (Ω Z : Type) where
  H : PhysicalHeaders m
  atCell : ∀ i, CellRead P Ω Z H i

namespace Layer
def single (A : CellRead P Ω Z H i) : Layer m P Ω Z :=
  ⟨H,Function.update (CellRead.blank H) i A⟩

theorem single_at (A : CellRead P Ω Z H i) : (single A).atCell i = A :=
  Function.update_self _ _ _

def weight (a : Layer m P Ω Z) (z : Z) (ω : Ω) :=
  ∏ j, ((a.atCell j).read z).weight ω

theorem single_weight (A : CellRead P Ω Z H i) (z : Z) (ω : Ω) :
    (single A).weight z ω = (A.read z).weight ω := by
  rw [weight,prod_eq_single_of_mem i (mem_univ i),single_at]
  intro j _ hj
  have he : (single A).atCell j = CellRead.blank H j := Function.update_of_ne hj _ _
  rw [he]
  rfl

variable (gate : Ω → Prop) (a : Layer m P Ω Z)

def data (n r : ℕ) : LocalData n P r Ω (family m) a.H where
  Q := Answer n m P r
  key := id
  ord _ _ := False
  read _ _ := 0
  raw _ := id
  source ω j := (a.atCell j).data.row ω
  mass ω := if gate ω then 1 else 0
  addr _ _ := rfl
  sorted _ _ _ _ := le_rfl
  nonneg _ := ite_nonneg zero_le_one le_rfl
  pos ω j := (a.atCell j).data.nonneg ω

variable (A : Fin e → Layer m P Ω Z)

def layout (n r : ℕ) : Layout n m P r e Ω Unit where
  alloc _ _ _ := family m
  headers _ b _ := (A b).H
  localData _ b _ := data gate (A b) n r

variable (header : Fin e → Context n m P r)

def view (z : Z) : Section (layout gate A n r) where
  base := ()
  header := header
  D b j := ((A b).atCell j).read z

theorem view_mass [NeZero e] (z : Z) (ω : Ω) :
    (view gate A header z).mass ω = if gate ω then ∏ b, (A b).weight z ω else 0 := by
  by_cases h : gate ω
  · simp [view,Section.mass,weight,layout,data,h]
  simp [view,Section.mass,layout,data,h,NeZero.ne e]

variable {X I C : Type} (b b' : Fin e) (j j' : Source m)
    (hne : (b,j) ≠ (b',j')) (G : Grid (m-j.1.val/2) q l) (G' : Grid (m-j'.1.val/2) q l)
    (hf : ((A b).atCell j).Fits q t l) (hf' : ((A b').atCell j').Fits q t l)
    (cut cut' : X → ℝ) (u : (I ⊕ C) ≃ Fin (slots q t l))

def pair (z : Z) : PairInputs (layout gate A n r) X I C q t l where
  view := view gate A header z
  b₁ := b
  b₂ := b'
  i₁ := j
  i₂ := j'
  distinct := hne
  G₁ := G
  G₂ := G'
  ord₁ := (hf z).1
  ord₂ := (hf' z).1
  room₁ := (hf z).2
  room₂ := (hf' z).2
  cut₁ := cut
  cut₂ := cut'
  u := u
  raw _ _ := Input.empty (by show (∅ : Finset _).card ≤ 8; simp)
  other c k _ := ((A c).atCell k).rest z

end Layer
end
end IntervalSums.Upper.NamedKey.GridFit
