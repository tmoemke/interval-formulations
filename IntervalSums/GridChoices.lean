/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridDraw
public import IntervalSums.GridFitAllocation
public import IntervalSums.CatalogueEvents

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single grid contribution to the enlarged tuple counts

The choices are the actual joint draw of the selector and the addresses.
Only the constructor sees the labels. The ordinary tuple and any fixed
verification transcript are parameters of the constructor. Their mass
may vanish on some words.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Draw
open Classical Finset Flow Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {a q t l n m P r e : ℕ} {X I C T Ω J : Type}
    {L : Layout n m P r e Ω J} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ b, Nonempty (I ↪ Child q t l b)]
    (μ : Law Bool) (v : Bool → Law X) (G : Grid a q l)
    (x : Ω → Fin (perfect a).size → ℝ) (cut : X → ℝ)
    (u : (I ⊕ C) ≃ Fin (slots q t l))

abbrev Marked (X : Type) (q l : ℕ) := X × Fin (q / 2^l)

structure Record (X I C : Type) (q t l : ℕ) where
  sel : I ↪ Place q t l
  source : I ⊕ C → Marked X q l
  children : Place q t l → Marked X q l

def record (d : Draw X I C q t l) (y : Lists q t l → Fin (q / 2^l)) : Record X I C q t l :=
  ⟨d.sel,fun i => (d.parent i,y (.inl (u i))),fun j => (d.kids j,y (atChild j))⟩

def truthful (ω : Ω) (d : Draw X I C q t l) :=
  record u d (d.labels G (x ω) cut u)

omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ b, Nonempty (I ↪ Child q t l b)] in
theorem repeated (ω : Ω) (d : Draw X I C q t l) (i : I) :
    (truthful G x cut u ω d).source (.inl i) =
      (truthful G x cut u ω d).children (d.sel i) :=
  d.tied G (x ω) cut u i

variable (b : Draw X I C q t l → L.Batch)
    (read : ∀ d, (b d).Answers → Lists q t l → Fin (q / 2^l))
    (pack : Record X I C q t l → Option T)

def choices : L.Choices T where
  Y := (experiment μ v q t l (I := I) (C := C)).Ω
  finite := inferInstance
  coefficient := (experiment μ v q t l (I := I) (C := C)).weight
  nonneg := (experiment μ v q t l (I := I) (C := C)).nonneg
  batch i := b ((experiment μ v q t l).draw i)
  make i y := pack (record u ((experiment μ v q t l).draw i) (read _ y))

variable (M : Ω → ℝ)
    (weight : ∀ ω d, (b d).weight ω = M ω)
    (correct : ∀ ω, M ω ≠ 0 → ∀ d, read d ((b d).answers ω) = d.labels G (x ω) cut u)

include weight correct in
theorem test (ω : Ω) (f : T → ℝ) :
    (choices μ v u b read pack).test ω f =
      M ω * (experiment μ v q t l).avg fun d =>
        (pack (truthful G x cut u ω d)).elim 0 f := by
  unfold Layout.Choices.test choices
  simp_rw [weight]
  by_cases h : M ω = 0
  · simp [h]
  simp_rw [correct ω h]
  rw [← mul_sum]
  rfl

variable (hμ : μ.Normal) (hv : ∀ j, (v j).Normal)

include weight correct hv in
theorem parent_test [Fintype X] (ω : Ω) (f : (I ⊕ C → Marked X q l) → ℝ) :
    (choices μ v u b read some).test ω (fun w => f w.source) =
      M ω * (((μ.bind v).map (code G (x ω) cut)).iid (I ⊕ C)).avg f := by
  rw [test μ v G x cut u b read some M weight correct]
  exact congrArg (M ω * ·) (parent_law G (x ω) cut u μ v hv f)

include weight correct hμ hv in
theorem child_test [Fintype X] (ω : Ω) (j : Bool)
    (f : (Child q t l j → Marked X q l) → ℝ) :
    (choices μ v u b read some).test ω (fun w => f (fun i => w.children ⟨j,i⟩)) =
      M ω * (((v j).map (code G (x ω) cut)).iid (Child q t l j)).avg f := by
  rw [test μ v G x cut u b read some M weight correct]
  exact congrArg (M ω * ·) (child_law G (x ω) cut u μ v hμ hv j f)

include weight correct hμ hv in
theorem selection {R : Type} (ω : Ω) (keep : (Place q t l → Marked X q l) → R)
    (f : (I ↪ Place q t l) → R → ℝ) :
    (choices μ v u b read some).test ω (fun w => f w.sel (keep w.children)) =
      M ω * (Sample.selections (Child q t l) I μ).avg fun e =>
        (Sample.children (Child q t l) v).avg fun z => f e (keep (code G (x ω) cut ∘ z)) := by
  rw [test μ v G x cut u b read some M weight correct]
  exact congrArg (M ω * ·) (deletion G (x ω) cut u μ v keep hμ hv f)

end
end IntervalSums.Upper.NamedKey.GridFit.Draw
