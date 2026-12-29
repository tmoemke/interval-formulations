/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramMarginals
public import IntervalSums.GramRationalFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Omitting every transcript

An empty transcript reads one even when the ordinary tuple is absent.
The occurrence test will then cancel the whole column.
-/
namespace IntervalSums.Signed.Gram.FramePlan
open Classical Finset Flow.TreeGram.Automaton Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H E k m M e : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (p : FramePlan n m M e)

local notation "Tuple" => Decor P X δ H E (TurnRead.rules k)

noncomputable def omitted : p.Column :=
  fun _ => ⟨Classical.arbitrary (PhysicalSeeds m M),fun _ => none⟩

theorem omitted_value (x : Flow.Tree Tuple) : (p.read p.omitted).eval x = 1 := by
  let s := Classical.arbitrary (PhysicalSeeds m M)
  have he (b : Fin e) :
      ((p s b).read (fun _ => none)).eval x =
        ∏ i : Source m, ((p s b i).read (LayerPlan.budget i) none).eval x :=
    productOf_value _ _
  have h : (p.read p.omitted).eval x =
      ∏ b : Fin e, ((p s b).read (fun _ => none)).eval x :=
    productOf_value _ _
  simp only [h,he,SlotPlan.read_none,Test.eval_fixed,prod_const_one]

end IntervalSums.Signed.Gram.FramePlan
