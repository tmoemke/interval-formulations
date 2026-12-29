/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridBatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous raw and grid labels for a local tuple constructor

Choose all address lists together. Every list can use a different
resolution and its own address distribution. The constructor reads
all the raw and grid labels and may reject answers. A final sum over
local contexts allows different headers and observations.
-/
namespace IntervalSums.Upper.NamedKey
open Classical Finset Flow Labels Labels.Multi
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e : ℕ} {Ω J Y T : Type}
    {L : Layout n m P r e Ω J}

namespace GridFit.Section

variable (s : Section L) (raw : ∀ b, Y → s.Raw b) (other : ∀ b i, Y → s.At b i)

abbrev Results (y : Y) :=
  (∀ b, Label (raw b y).q) × (∀ b i, Label (other b i y).q)

def read (y : Y) (z : (s.together raw other y).Answers) : s.Results raw other y :=
  ⟨fun b j => z b (.inl j),fun b i => s.extract raw other b i y z⟩

def labels (ω : Ω) (y : Y) : s.Results raw other y :=
  ⟨fun b => (raw b y).tests.labelOf (fun i =>
    (L.localData s.base b (s.header b)).read i ((L.localData s.base b (s.header b)).raw ω i)),
   fun b i => (other b i y).tests.labelOf ((s.D b i).value ω)⟩

theorem read_all (ω : Ω) (y : Y) :
    s.read raw other y ((s.together raw other y).answers ω) = s.labels raw other ω y := by
  apply Prod.ext
  · exact funext fun b => funext fun j =>
      raw_label (s.D b) (raw b y) (fun i => other b i y) ω j
  exact funext fun b => funext fun i => s.recover raw other b i ω y

variable (π : Law Y) (pack : ∀ y, s.Results raw other y → Option T)

def joint : L.Choices T where
  Y := π.Ω
  finite := π.finite
  coefficient := π.weight
  nonneg := π.nonneg
  batch j := s.together raw other (π.draw j)
  make j z := pack (π.draw j) (s.read raw other (π.draw j) z)

theorem joint_test (ω : Ω) (f : T → ℝ) :
    (s.joint raw other π pack).test ω f =
      s.mass ω * π.avg fun y => (pack y (s.labels raw other ω y)).elim 0 f := by
  simp only [Layout.Choices.test,joint,weight,read_all,Law.avg,mul_sum]

end GridFit.Section

namespace Layout.Choices

variable {R : Type} [Fintype R] (C : R → L.Choices T)

def merge : L.Choices T where
  Y := Σ j, (C j).Y
  finite := inferInstance
  coefficient p := (C p.1).coefficient p.2
  nonneg p := (C p.1).nonneg p.2
  batch p := (C p.1).batch p.2
  make p := (C p.1).make p.2

theorem merge_test (ω : Ω) (f : T → ℝ) :
    (merge C).test ω f = ∑ j, (C j).test ω f := by
  unfold test merge
  rw [Fintype.sum_sigma]

/-- Every nonnegative test of the constructed tuple is observable in
the original layout, even before gluing a tree. -/
theorem observable [Fintype Ω] (D : L.Choices T) (f : T → ℝ) (hf : ∀ t, 0 ≤ f t) :
    Signed.Observable L.records (fun ω => D.test ω f) := by
  apply Signed.Observable.sum (fun i ω => (D.batch i).weight ω *
    (D.coefficient i * (D.make i ((D.batch i).answers ω)).elim 0 f))
  intro i
  apply (D.batch i).observable (fun y => D.coefficient i * (D.make i y).elim 0 f)
  intro y
  apply mul_nonneg (D.nonneg i)
  cases D.make i y with
  | none => exact le_rfl
  | some t => exact hf t

end Layout.Choices
end
end IntervalSums.Upper.NamedKey
