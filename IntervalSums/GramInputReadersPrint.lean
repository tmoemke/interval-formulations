/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramClosedExtra
public import IntervalSums.GramInputReaders
public import IntervalSums.GramEmit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Printing the two rational LPs from the frame plans and header tests

All finite alphabets are computed from the input. In particular the
tuple and node sets use the rational scale plan, and a frame contributes
only its own transcript columns.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.Uniform Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option quotPrecheck false

variable {n m M : ℕ} {S A I Z T : Type} {P : Instance n A S I Z}

def fullAlphabet [Fintype T] (Q : FullPlan n m M T) : Fintype (FullColumn Q) := by
  letI : ∀ v w, Fintype (Q v w).Column := fun v w => (Q v w).alphabet
  unfold FullColumn
  infer_instance

def fullEquality [DecidableEq T] (Q : FullPlan n m M T) : DecidableEq (FullColumn Q) := by
  letI : ∀ v w, DecidableEq (Q v w).Column := fun v w => (Q v w).equality
  unfold FullColumn
  infer_instance

def codedAlphabet [Fintype T] (Q : CodedPlan n m M T) : Fintype (CodedColumn Q) := by
  letI : ∀ v w, Fintype (Q v w).Column := fun v w => (Q v w).alphabet
  unfold CodedColumn Upper.Uniform.Column
  infer_instance

def codedEquality [DecidableEq T] (Q : CodedPlan n m M T) : DecidableEq (CodedColumn Q) := by
  letI : ∀ v w, DecidableEq (Q v w).Column := fun v w => (Q v w).equality
  unfold CodedColumn Upper.Uniform.Column
  infer_instance

section Equality

variable {H D k : ℕ} {X : Fin n → A → ℕ} {δ : ℝ} [DecidableEq S]

def stateEquality : DecidableEq (Ordinary.State n H D S) :=
  fun x y => decidable_of_iff (x.code = y.code) Ordinary.State.code_inj.eq_iff

def nodeEquality : DecidableEq (Grammar.Nodes n H D k S) := by
  letI : DecidableEq (Ordinary.State n H D S) := stateEquality
  exact inferInstanceAs (DecidableEq (Ordinary.State n H D S × Option (Fin (2^k))))

def tupleEquality [DecidableEq A] : DecidableEq (Decor P X δ H D (TurnRead.rules k)) := by
  letI : DecidableEq (Ordinary.State n H D S) := stateEquality
  letI : DecidableEq (Ordinary.Tuple P X δ H D) :=
    fun x y => decidable_of_iff (Ordinary.tupleCode x = Ordinary.tupleCode y)
      Ordinary.tupleCode_inj.eq_iff
  unfold Decor Decorated.Tuple
  infer_instance

end Equality

variable [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) {k : ℕ}
    (s : Enumerate.Input S) (a : Enumerate.Input A)
    [Fintype A] [Fintype Z] [DecidableEq I] [DecidableEq S] [DecidableEq Z] [DecidableEq A]
    [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

local notation "V₀" => d.model ε q hn he he'
local notation "F₀" => d.modelPrices ε q hn he he'
local notation "t₀" => d.coords_eq ε q (d.matches ε q hn he he') hμ
local notation "Tuple" => TurnRead.Choice P V₀ k
local notation "Nodes" => Grammar.Nodes n (V₀).H (Scale.digits ε) k S


local notation "H₀" => (d.plan ε q).height
local notation "At" => ChoiceAt P H₀ k
local notation "NodeAt" => fun x : DataAt n A => Grammar.Nodes n H₀ x.2.2 k S

private def checkedTuple : DecidableEq Tuple :=
  withData d ε q hn he he' (fun x => DecidableEq (At x)) (fun _ => tupleEquality)

private def checkedNode : DecidableEq Nodes :=
  withData d ε q hn he he' (fun x => DecidableEq ((NodeAt) x)) (fun _ => nodeEquality)

private def checkedPrepare {C : Type} [Fintype C] [DecidableEq C]
    (M : C → Test Tuple) (Y : Z → Test Tuple) (K : ℕ) : Prepared n A Z :=
  withData d ε q hn he he' (fun x => Fintype (At x) → Fintype ((NodeAt) x) → DecidableEq ((NodeAt) x) →
      DecidablePred (Decorated.grammar P x.1 x.2.1 H₀ x.2.2 (TurnRead.rules k)).root →
      (C → Test (At x)) → (Z → Test (At x)) → Prepared n A Z)
    (fun _ _ _ _ _ M Y => Grammar.prepare M Y K)
    (d.modelTuples ε q hn he he' k s a) (d.modelNodes ε q hn he he' k s)
    (checkedNode d ε q hn he he') (d.modelRoot ε q hn he he' k) M Y

def localPrepare (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple) : Prepared n A Z := by
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k s a
  letI : DecidableEq Tuple := checkedTuple d ε q hn he he'
  letI := fullAlphabet Q
  letI := fullEquality Q
  letI := localExtraAlphabet P μ d ε q hn he he' hμ weighted m M F₀
    (d.coords ε q weighted) (t₀ weighted)
  letI := localExtraEquality P μ d ε q hn he he' hμ weighted m M F₀
    (d.coords ε q weighted) (t₀ weighted)
  exact checkedPrepare d ε q hn he he' s a (localTests d ε q hn he he' hμ weighted Q g)
    (score d ε q hn he he' weighted m M) (Full.cap m)

def localPrint (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple) : Printed n A Z :=
  (localPrepare d ε q hn he he' hμ weighted s a Q g).lp

theorem localPrint_eq (Q : FullPlan n m M Tuple) (g : FullGate n m M Tuple) :
    localPrint d ε q hn he he' hμ weighted s a Q g =
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k s a
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Nodes := d.modelNodes ε q hn he he' k s
  letI : DecidableEq Nodes := nodeEquality
  letI : DecidablePred (TurnRead.base P V₀ k).root := d.modelRoot ε q hn he he' k
  letI := fullAlphabet Q
  letI := fullEquality Q
  letI := localExtraAlphabet P μ d ε q hn he he' hμ weighted m M F₀
    (d.coords ε q weighted) (t₀ weighted)
  letI := localExtraEquality P μ d ε q hn he he' hμ weighted m M F₀
    (d.coords ε q weighted) (t₀ weighted)
  Grammar.emit (localTests d ε q hn he he' hμ weighted Q g)
    (score d ε q hn he he' weighted m M) (Full.cap m) := by
  unfold localPrint localPrepare
  rw [checkedTuple, withData_eq, checkedPrepare, withData_eq, checkedNode, withData_eq]
  rfl

def codedPrepare (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple) : Prepared n A Z := by
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k s a
  letI : DecidableEq Tuple := checkedTuple d ε q hn he he'
  letI := codedAlphabet Q
  letI := codedEquality Q
  letI := codedExtraAlphabet P μ d ε q hn he he' hμ m M F₀
    (d.coords ε q false) (t₀ false)
  letI := codedExtraEquality P μ d ε q hn he he' hμ m M F₀
    (d.coords ε q false) (t₀ false)
  exact checkedPrepare d ε q hn he he' s a (codedTests d ε q hn he he' hμ Q g)
    (score d ε q hn he he' false m M) (Full.cap m)

def codedPrint (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple) : Printed n A Z :=
  (codedPrepare d ε q hn he he' hμ s a Q g).lp

theorem codedPrint_eq (Q : CodedPlan n m M Tuple) (g : CodedGate n m Tuple) :
    codedPrint d ε q hn he he' hμ s a Q g =
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k s a
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Nodes := d.modelNodes ε q hn he he' k s
  letI : DecidableEq Nodes := nodeEquality
  letI : DecidablePred (TurnRead.base P V₀ k).root := d.modelRoot ε q hn he he' k
  letI := codedAlphabet Q
  letI := codedEquality Q
  letI := codedExtraAlphabet P μ d ε q hn he he' hμ m M F₀
    (d.coords ε q false) (t₀ false)
  letI := codedExtraEquality P μ d ε q hn he he' hμ m M F₀
    (d.coords ε q false) (t₀ false)
  Grammar.emit (codedTests d ε q hn he he' hμ Q g)
    (score d ε q hn he he' false m M) (Full.cap m) := by
  unfold codedPrint codedPrepare
  rw [checkedTuple, withData_eq, checkedPrepare, withData_eq, checkedNode, withData_eq]
  rfl

end IntervalSums.TurnRead.Physical.Build.Closed
