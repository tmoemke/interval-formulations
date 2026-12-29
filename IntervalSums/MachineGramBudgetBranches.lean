/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetCompile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The two algebraic branches of the printed scalar LP -/

namespace IntervalSums.Machine.GramLP.Request
open Signed.Gram Signed.Gram.Parameters TurnRead.Physical.Build.Closed

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
noncomputable section

variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n)
    [Fintype I] [Nonempty I] (hμ : ∀ i, 0 ≤ p.μ i)

def directOrder := order p.power n (1/p.ε)
def physicalOrder := order .infty n (1/p.ε)
def weighted := Parameters.useMass p.power n (1/p.ε)
def direct := Parameters.useLocal p.power n (1/p.ε)


def localPlan : FullPlan n p.m p.directOrder p.Tuple :=
  inputFullPlan p.d p.ε p.qs p.hn p.he p.h1 p.m p.directOrder p.k p.weighted

def physicalPlan : CodedPlan n p.m p.physicalOrder p.Tuple :=
  inputCodedPlan p.d p.ε p.qs p.hn p.he p.h1 p.m p.physicalOrder p.k

def localGate : FullGate n p.m p.directOrder p.Tuple :=
  inputFullGate p.d p.ε p.qs p.hn p.he p.h1 p.m p.directOrder p.k p.weighted

def physicalGate : CodedGate n p.m p.Tuple :=
  inputCodedGate p.d p.ε p.qs p.hn p.he p.h1 p.m p.physicalOrder p.k

def localY : Z → Test p.Tuple :=
  score p.d p.ε p.qs p.hn p.he p.h1 p.weighted p.m p.directOrder

def codedY : Z → Test p.Tuple :=
  score p.d p.ε p.qs p.hn p.he p.h1 false p.m p.physicalOrder

variable [DecidableEq S] [DecidableEq A]

def localM :=
  letI : DecidableEq p.Tuple := tupleEquality
  localTests p.d p.ε p.qs p.hn p.he p.h1 hμ p.weighted p.localPlan p.localGate

def codedM :=
  letI : DecidableEq p.Tuple := tupleEquality
  codedTests p.d p.ε p.qs p.hn p.he p.h1 hμ p.physicalPlan p.physicalGate

variable [Fintype A] [Fintype Z] [DecidableEq Z] [DecidableEq I]
    [DecidablePred p.P.initial] [DecidablePred p.P.final]
    [∀ j s a t, Decidable (p.P.transition j s a t)]

theorem local_builds (h : p.direct = true) :
    p.Builds (p.localM hμ) p.localY (p.matrix hμ) := by
  have hh := localPrint_eq p.d p.ε p.qs p.hn p.he p.h1 hμ p.weighted p.ss p.aa
    p.localPlan p.localGate
  change p.Builds _ _ (if p.direct then
    localPrint p.d p.ε p.qs p.hn p.he p.h1 hμ p.weighted p.ss p.aa p.localPlan p.localGate
    else codedPrint p.d p.ε p.qs p.hn p.he p.h1 hμ p.ss p.aa p.physicalPlan p.physicalGate)
  rw [if_pos h]
  exact ⟨_,_,_,_,_,_,hh⟩

theorem coded_builds (h : p.direct = false) :
    p.Builds (p.codedM hμ) p.codedY (p.matrix hμ) := by
  have hh := codedPrint_eq p.d p.ε p.qs p.hn p.he p.h1 hμ p.ss p.aa p.physicalPlan p.physicalGate
  change p.Builds _ _ (if p.direct then
    localPrint p.d p.ε p.qs p.hn p.he p.h1 hμ p.weighted p.ss p.aa p.localPlan p.localGate
    else codedPrint p.d p.ε p.qs p.hn p.he p.h1 hμ p.ss p.aa p.physicalPlan p.physicalGate)
  rw [if_neg (by simp [h])]
  exact ⟨_,_,_,_,_,_,hh⟩

end
end IntervalSums.Machine.GramLP.Request
