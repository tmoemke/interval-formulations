/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Separating stored rows from objective-dependent tests

Two layers can have different sets of observations and different
comparison policies. Only the headers and physical rows contribute
to the layout. The tuple gate and the raw data are fixed separately.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Flow
noncomputable section

set_option synthInstance.maxSize 4096

variable {m P n r e : ℕ} {Ω V Z Z' : Type}

def Layer.Same (a : Layer m P Ω Z) (b : Layer m P Ω Z') : Prop :=
  a.H = b.H ∧ ∀ i, HEq (a.atCell i).data.row (b.atCell i).data.row

theorem Layer.same_single {H : PhysicalHeaders m} {i : Source m}
    (a : CellRead P Ω Z H i) (b : CellRead P Ω Z' H i) (h : a.data = b.data) :
    Layer.Same (Layer.single a) (Layer.single b) := by
  refine ⟨rfl,?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    rw [single_at,single_at,h]
  have ha : (single a).atCell j = CellRead.blank H j := Function.update_of_ne hj _ _
  have hb : (single b).atCell j = CellRead.blank H j := Function.update_of_ne hj _ _
  rw [ha,hb]
  rfl


structure Stored (m P : ℕ) (Ω : Type) where
  H : PhysicalHeaders m
  rows : ∀ i, Holder m P Ω H i

def Layer.stored (a : Layer m P Ω Z) : Stored m P Ω :=
  ⟨a.H,fun i => (a.atCell i).data⟩

theorem Layer.Same.stored_eq {a : Layer m P Ω Z} {b : Layer m P Ω Z'}
    (h : a.Same b) : a.stored = b.stored := by
  rcases a with ⟨H,f⟩
  rcases b with ⟨H',g⟩
  obtain ⟨he,h⟩ := h
  change H = H' at he
  subst H'
  have he : (fun i => (f i).data) = fun i => (g i).data := by
    funext i
    have hr : (f i).data.row = (g i).data.row := eq_of_heq (h i)
    cases hf : (f i).data
    cases hg : (g i).data
    rw [hf,hg] at hr
    simp only [Holder.mk.injEq]
    exact hr
  exact congrArg (Stored.mk H) he

namespace CatalogueData

def rows (d : CatalogueData n m P r e Ω V) (v : V) (w : Context n m P r) (b : Fin e) :=
  ((d.frame v w).atLayer b).stored

variable [DecidableEq V] (x : Ω → Flow.Tree V)

def fromRows (choose : Ω → V → Headers n m P r)
    (raw : V → Context n m P r → Fin e → Raw n m P r Ω)
    (data : V → Context n m P r → Fin e → Stored m P Ω) : Layout n m P r e Ω V where
  alloc _ _ _ := family m
  headers v b w := (data v w b).H
  localData v b w := {
    Q := (raw v w b).Q
    key := (raw v w b).key
    ord := (raw v w b).ord
    read := (raw v w b).read
    raw := (raw v w b).raw
    source ω i := ((data v w b).rows i).row ω
    mass ω := @ite ℝ (0 < (x ω).count v ∧ w.1 = choose ω v) (Classical.propDecidable _) 1 0
    addr := (raw v w b).addr
    sorted := (raw v w b).sorted
    nonneg _ := by split <;> simp
    pos ω i := ((data v w b).rows i).nonneg ω }

/-- Equality of the actual layouts, including the complete column
alphabet and every entry of every word. -/
theorem layout_eq {d d' : CatalogueData n m P r e Ω V}
    (hc : d.choose = d'.choose) (hr : d.raw = d'.raw)
    (hs : ∀ v w b, ((d.frame v w).atLayer b).Same ((d'.frame v w).atLayer b)) :
    d.layout x = d'.layout x := by
  have he : d.rows = d'.rows := funext fun v => funext fun w => funext fun b =>
    (hs v w b).stored_eq
  change fromRows x d.choose d.raw d.rows = fromRows x d'.choose d'.raw d'.rows
  rw [hc,hr,he]

end CatalogueData
end
end IntervalSums.Upper.NamedKey.GridFit
