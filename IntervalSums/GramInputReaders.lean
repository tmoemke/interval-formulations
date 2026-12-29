/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReadersIndex
public import IntervalSums.GramInputExtra
public import IntervalSums.GramClosedInput
public import IntervalSums.GramOutputValue
public import IntervalSums.GramRationalFull
public import IntervalSums.GramRationalPacked
public import IntervalSums.GramRationalAlphabet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Assembling the rational test tables

An ordinary header, or a skeleton together with its comparison script,
selects one frame. The main columns test the occurrence of the tuple,
the header condition and all the selected transcripts on the same tree.
The supplemental and output columns use the input scale plan directly.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.Uniform Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable {n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}

section Plans
variable {m M : ℕ}

abbrev FullPlan (n m M : ℕ) (T : Type) :=
  T → FullKey n m M 16 → FramePlan n m M 16

abbrev CodedPlan (n m M : ℕ) (T : Type) :=
  T → Skeleton n m 16 → FramePlan n m M 16

abbrev FullGate (n m M : ℕ) (T : Type) := T → FullKey n m M 16 → Test T

abbrev CodedGate (n m : ℕ) (T : Type) :=
  T → Skeleton n m 16 → Comparison.Seed _ (zero_lt_one.trans (scale_gt n m)) →
    (Location m 16 × Bool → Script (Uniform.scale n m) (Uniform.scale n m)) → Test T

abbrev FullColumn {T : Type} (Q : FullPlan n m M T) :=
  Σ v : T, Σ w : FullKey n m M 16, (Q v w).Column

abbrev CodedColumn {T : Type} (Q : CodedPlan n m M T) :=
  Upper.Uniform.Column (zero_lt_one.trans (scale_gt n m)) (Uniform.scale n m)
    (Location m 16 × Bool) (Σ v : T, Σ w : Skeleton n m 16, (Q v w).Column)

section Main

variable {H D k : ℕ} {X : Fin n → A → ℕ} {δ : ℝ}
    [DecidableEq (Decor P X δ H D (TurnRead.rules k))]

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def fullMain (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple)
    (j : FullColumn Q) : Test Tuple :=
  gated j.1 (g j.1 j.2.1) (Q j.1 j.2.1).read j.2.2

def codedMain (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple)
    (j : CodedColumn Q) : Test Tuple :=
  gated j.2.2.1 (g j.2.2.1 j.2.2.2.1 j.1 j.2.1)
    (Q j.2.2.1 j.2.2.2.1).read j.2.2.2.2

theorem fullMain_nonneg (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple)
    (hg : ∀ v w, Flow.TreeGram.Bits (g v w).read)
    (x : Flow.Tree Tuple) (j : FullColumn Q) :
    0 ≤ ((fullMain Q g j).read.value x : ℝ) :=
  (gated_bits j.1 (g j.1 j.2.1) (Q j.1 j.2.1).read (hg _ _) j.2.2
    ((Q j.1 j.2.1).read_bits _)).value_nonneg x

theorem codedMain_nonneg (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple)
    (hg : ∀ v w t e, Flow.TreeGram.Bits (g v w t e).read)
    (x : Flow.Tree Tuple) (j : CodedColumn Q) :
    0 ≤ ((codedMain Q g j).read.value x : ℝ) :=
  (gated_bits j.2.2.1 (g j.2.2.1 j.2.2.2.1 j.1 j.2.1) (Q j.2.2.1 j.2.2.2.1).read
    (hg _ _ _ _) j.2.2.2.2 ((Q j.2.2.1 j.2.2.2.1).read_bits _)).value_nonneg x

end Main
end Plans

variable [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ) {k : ℕ}

local notation "V₀" => d.model ε q hn he he'
local notation "H₀" => (d.plan ε q).height
local notation "F₀" => d.modelPrices ε q hn he he'
local notation "t₀" => d.coords_eq ε q (d.matches ε q hn he he') hμ
local notation "Tuple" => TurnRead.Choice P V₀ k
local notation "At" => ChoiceAt P H₀ k

def score (z : Z) : Test Tuple :=
  withData d ε q hn he he' (fun x => Test (At x)) (fun _ =>
    Literal.output (H := H₀) F₀ z (d.coords ε q weighted ((F₀).level z)) M m)

theorem score_value (z : Z) (R : RankData n H₀) {x : Flow.Tree Tuple}
    (hx : (TurnRead.base P V₀ k).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i) (hm : m ≤ k) (hk : Full.cap m ≤ k) :
    ((score d ε q hn he he' weighted m M z).eval x : ℝ) =
      rawPayoff P V₀ μ hμ weighted m M R z
        (rankSelection P V₀ μ hμ weighted m M R z) := by
  rw [score, withData_eq]
  refine Literal.output_value P V₀ μ hμ weighted R z hx hr _ M ?_ hm hk F₀
  intro i
  rw [← (F₀).level_eq]
  exact t₀ weighted _ _

variable [DecidableEq (TurnRead.Choice P (d.model ε q hn he he') k)]

private def checkedMain {m M : ℕ} (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple) :
    FullColumn Q → Test Tuple :=
  withData d ε q hn he he' (fun x => DecidableEq (At x) →
    (Q : FullPlan n m M (At x)) → FullGate n m M (At x) → FullColumn Q → Test (At x))
    (fun _ _ => fullMain) inferInstance Q g

private def checkedLocalInput : Extra m M P V₀ μ hμ weighted → Test Tuple :=
  withData d ε q hn he he' (fun x => Extra m M P V₀ μ hμ weighted → Test (At x))
    (fun _ => localInput d ε q hn he he' hμ weighted m M F₀
      (d.level ε q) d.endpoints (d.coords ε q weighted) (t₀ weighted))

def localTests {m M : ℕ} (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple) :
    FullColumn Q ⊕ Extra m M P V₀ μ hμ weighted → Test Tuple :=
  Sum.elim (checkedMain d ε q hn he he' Q g) (checkedLocalInput d ε q hn he he' hμ weighted m M)

private def checkedCodedMain {m M : ℕ} (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple) :
    CodedColumn Q → Test Tuple :=
  withData d ε q hn he he' (fun x => DecidableEq (At x) →
    (Q : CodedPlan n m M (At x)) → CodedGate n m (At x) → CodedColumn Q → Test (At x))
    (fun _ _ => codedMain) inferInstance Q g

private def checkedCodedInput : CompressedExtra P V₀ μ hμ m M → Test Tuple :=
  withData d ε q hn he he' (fun x => CompressedExtra P V₀ μ hμ m M → Test (At x))
    (fun _ => codedInput d ε q hn he he' hμ m M F₀
      (d.level ε q) d.endpoints (d.coords ε q false) (t₀ false))

def codedTests {m M : ℕ} (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple) :
    CodedColumn Q ⊕ CompressedExtra P V₀ μ hμ m M → Test Tuple :=
  Sum.elim (checkedCodedMain d ε q hn he he' Q g) (checkedCodedInput d ε q hn he he' hμ m M)

theorem localTests_eq {m M : ℕ} (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple) :
    localTests d ε q hn he he' hμ weighted Q g =
    Sum.elim (fullMain Q g) (localExtra P V₀ μ hμ weighted m M F₀
      (d.level ε q) d.endpoints (d.coords ε q weighted) (t₀ weighted)) := by
  rw [localTests, checkedMain, checkedLocalInput, withData_eq, withData_eq]
  exact congrArg (Sum.elim (fullMain Q g)) (localInput_eq d ε q hn he he' hμ weighted m M F₀
    (d.level ε q) d.endpoints (d.coords ε q weighted) (t₀ weighted))

theorem codedTests_eq {m M : ℕ} (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple) :
    codedTests d ε q hn he he' hμ Q g =
    Sum.elim (codedMain Q g) (codedExtra P V₀ μ hμ m M F₀
      (d.level ε q) d.endpoints (d.coords ε q false) (t₀ false)) := by
  rw [codedTests, checkedCodedMain, checkedCodedInput, withData_eq, withData_eq]
  exact congrArg (Sum.elim (codedMain Q g)) (codedInput_eq d ε q hn he he' hμ m M F₀
    (d.level ε q) d.endpoints (d.coords ε q false) (t₀ false))

end IntervalSums.TurnRead.Physical.Build.Closed
