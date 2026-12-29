/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairDraw
public import IntervalSums.RoleContext

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Two simultaneous grid inputs for one address experiment

The indices are distinct catalogue locations. They may refer to a
common physical mark. All other locations, including a verifier running
down the same edge, retain their earlier observations. Both source
vectors are read on the very same draw of the addresses and selectors.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Flow Labels Labels.Multi Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e q t l : ℕ} {Ω J X I C T : Type}
    {L : Layout n m P r e Ω J}

structure PairInputs (L : Layout n m P r e Ω J) (X I C : Type) (q t l : ℕ) where
  view : Section L
  b₁ : Fin e
  i₁ : Source m
  b₂ : Fin e
  i₂ : Source m
  distinct : (b₁,i₁) ≠ (b₂,i₂)
  G₁ : Grid (m-i₁.1.val/2) q l
  G₂ : Grid (m-i₂.1.val/2) q l
  ord₁ : ∀ j k, (perfect (m-i₁.1.val/2)).leftOf j k → (view.D b₁ i₁).R.ord j k
  ord₂ : ∀ j k, (perfect (m-i₂.1.val/2)).leftOf j k → (view.D b₂ i₂).R.ord j k
  room₁ : ∀ K, K.card ≤ min (q / 2^l) (capacity q t l) → (view.D b₁ i₁).R.allows K
  room₂ : ∀ K, K.card ≤ min (q / 2^l) (capacity q t l) → (view.D b₂ i₂).R.allows K
  cut₁ : X → ℝ
  cut₂ : X → ℝ
  u : (I ⊕ C) ≃ Fin (slots q t l)
  raw : ∀ b, Draw X I C q t l → view.Raw b
  other : ∀ b i, Draw X I C q t l → view.At b i

namespace Section
variable (s : Section L) (b : Fin e) (i : Source m) (G : Grid (m-i.1.val/2) q l)
    (ord : ∀ j k, (perfect (m-i.1.val/2)).leftOf j k → (s.D b i).R.ord j k)
    (room : ∀ K, K.card ≤ min (q / 2^l) (capacity q t l) → (s.D b i).R.allows K)
    (cut : X → ℝ) (u : (I ⊕ C) ≃ Fin (slots q t l))

theorem untouched (V : ∀ b i, Draw X I C q t l → s.At b i)
    (c : Fin e) (j : Source m) (h : (c,j) ≠ (b,i)) :
    s.insertGrid b i G ord room cut u V c j = V c j := by
  by_cases hb : c = b
  · subst c
    have hj : j ≠ i := fun e => h (e ▸ rfl)
    rw [insertGrid,Function.update_self,Function.update_of_ne hj]
  rw [insertGrid,Function.update_of_ne hb]

end Section

namespace PairInputs
variable (p : PairInputs L X I C q t l)

abbrev x₁ (ω : Ω) := (p.view.D p.b₁ p.i₁).value ω
abbrev x₂ (ω : Ω) := (p.view.D p.b₂ p.i₂).value ω
abbrev left := p.view.grid p.b₁ p.i₁ p.G₁ p.ord₁ p.room₁ p.cut₁ p.u
abbrev right := p.view.grid p.b₂ p.i₂ p.G₂ p.ord₂ p.room₂ p.cut₂ p.u

def inputs : ∀ b i, Draw X I C q t l → p.view.At b i :=
  p.view.insertGrid p.b₂ p.i₂ p.G₂ p.ord₂ p.room₂ p.cut₂ p.u
    (p.view.insertGrid p.b₁ p.i₁ p.G₁ p.ord₁ p.room₁ p.cut₁ p.u p.other)

theorem first : p.inputs p.b₁ p.i₁ = p.left := by
  rw [inputs,Section.untouched _ _ _ _ _ _ _ _ _ _ _ p.distinct,Section.inserted]

theorem second : p.inputs p.b₂ p.i₂ = p.right := by
  rw [inputs,Section.inserted]

theorem other_kept (b : Fin e) (i : Source m)
    (h₁ : (b,i) ≠ (p.b₁,p.i₁)) (h₂ : (b,i) ≠ (p.b₂,p.i₂)) :
    p.inputs b i = p.other b i := by
  rw [inputs,Section.untouched _ _ _ _ _ _ _ _ _ _ _ h₂,Section.untouched _ _ _ _ _ _ _ _ _ _ _ h₁]

private def castLabels {K : Type} {ord : K → K → Prop} {allows : Finset K → Prop}
    {A B : Input ord allows} (h : A = B) (y : Label A.q) : Label B.q := h ▸ y

private theorem castLabels_truth {K : Type} {ord : K → K → Prop} {allows : Finset K → Prop}
    {A B : Input ord allows} (h : A = B) (x : K → ℝ) :
    castLabels h (A.tests.labelOf x) = B.tests.labelOf x := by
  cases h
  rfl

abbrev Results (d : Draw X I C q t l) := p.view.Results p.raw p.inputs d

def record (d : Draw X I C q t l) (y : p.Results d) : Draw.PairRecord X I C q t l :=
  Draw.pairRecord p.u d
    (castLabels (congrFun p.first d) (y.2 p.b₁ p.i₁))
    (castLabels (congrFun p.second d) (y.2 p.b₂ p.i₂))

theorem record_truth (ω : Ω) (d : Draw X I C q t l) :
    p.record d (p.view.labels p.raw p.inputs ω d) =
      Draw.pairTruth p.G₁ p.G₂ (p.x₁ ω) (p.x₂ ω) p.cut₁ p.cut₂ p.u d := by
  simp only [record,Section.labels,castLabels_truth]
  rfl

variable [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ j, Nonempty (I ↪ Child q t l j)] (μ : Law Bool) (v : Bool → Law X)
    (hμ : μ.Normal) (hv : ∀ j, (v j).Normal) (encode : Draw.PairRecord X I C q t l → T)

def experiment : L.Experiment T where
  view := p.view
  I := Unit
  finite := inferInstance
  eq := inferInstance
  X _ := Draw X I C q t l
  values _ := inferInstance
  draw _ := Draw.experiment μ v q t l
  normal _ := Draw.experiment_normal μ v q t l hμ hv
  raw b z := p.raw b (z ())
  inputs b i z := p.inputs b i (z ())
  pack z y := some (encode (p.record (z ()) y))

theorem correct (ω : Ω) (z : Unit → Draw X I C q t l) :
    let c := p.experiment μ v hμ hv encode
    c.pack z (c.view.labels c.raw c.inputs ω z) =
      some (encode (Draw.pairTruth p.G₁ p.G₂ (p.x₁ ω) (p.x₂ ω) p.cut₁ p.cut₂ p.u (z ()))) :=
  congrArg (fun r => some (encode r)) (p.record_truth ω (z ()))

end PairInputs
end
end IntervalSums.Upper.NamedKey.GridFit
