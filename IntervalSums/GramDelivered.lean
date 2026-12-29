/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEmit
public import IntervalSums.GramBatchRate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size, work and correctness of a printed rational formulation

The column bound for the tests is separate from the inequality count
after installing shifts and the positive and negative parts of the
coefficients of the Gram matrix. Neither count uses the number of
legal derivations.
-/
namespace IntervalSums.Signed.Gram
open Mixed Flow Flow.TreeGram Upper Upper.NamedKey.GridFit Candidates

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

namespace Printed

variable {n : ℕ} {S A I Z : Type} [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z] (q : Printed n A Z)

attribute [local instance] finite equal

def Bounded (U R : ℝ) (r L : ℕ) : Prop :=
  (q.size:ℝ) ≤ U ∧ ∃ w : ℕ, (∀ i j, Fits w (q.row i j)) ∧
    (((q.data.ops * (L + Grammar.stepBits w)^r : ℕ) : ℝ) ≤ R)

def Realizes (P : Instance n A S I Z) : Prop :=
  ∀ x : AcceptedWord P, ∃ y, (letters x.val,y) ∈ q.region

end Printed

namespace Grammar
variable {n N r L C₀ : ℕ} {S A I Z C : Type} [Fintype I] [Fintype S]
    [Fintype A] [Fintype Z] [Fintype C] [DecidableEq A] [DecidableEq C] [DecidableEq Z]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    (X : C → Test (TurnRead.Choice P V (memoryAt ε)))
    (Y : Z → Test (TurnRead.Choice P V (memoryAt ε)))

local notation "m₀" => height 17 (1/ε)
local notation "k₀" => memoryAt ε
local notation "K₀" => Full.cap m₀
local notation "G₀" => TurnRead.base P V k₀
local notation "lp" => emit X Y K₀

variable [Fintype (TurnRead.Choice P V (memoryAt ε))]
    [Fintype (Nodes n V.H (Scale.digits ε) (memoryAt ε) S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) (memoryAt ε) S)]
    [DecidablePred (TurnRead.base P V (memoryAt ε)).root]
    {p : Exponent} {R : ℝ}

theorem emit_bounded
    (hn : 2 ≤ n) (hN : n ≤ N) (he : 0 < ε) (he' : ε ≤ 1)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N)
    (hC : (Fintype.card C:ℝ) ≤ bound p n N (1/ε) C₀)
    (hw : Work X Y m₀ R r L) :
    (lp).Bounded (bound p n N (1/ε) (Time.D' C₀ 56)) R r L := by
  obtain ⟨w,prec,hcost⟩ := hw
  refine ⟨?_,w,prec.1,hcost⟩
  let B := Time.B n N ε p C₀
  have a := resources_sq V he he' (by omega) (by omega) (by omega) (by omega)
    (Time.enumeration n N ε p C₀)
  have hc : Fintype.card C ≤ B := Nat.cast_le.mp (hC.trans (Time.columns n N ε p C₀))
  have hf := (matrix_within a.toAllowance.enough a.length a.height
    a.alphabet a.addresses hc a.toAllowance.cap).2
  have haux : (lp).size ≤ Fintype.card (Output (Columns C n V.H K₀) (axes n A Z)) := by
    change Fintype.card (Aux (Columns C n V.H K₀) (axes n A Z)) ≤ _
    exact Fintype.card_le_of_injective (fun t => some (Sum.inl t))
      (fun _ _ h => Sum.inl.inj (Option.some.inj h))
  exact Time.cost_le p C₀ 56 hn hN he he' le_rfl
    (haux.trans (le_trans hf (Nat.pow_le_pow_left (Nat.le_add_right _ _) 56)))

variable [Nonempty I] [Fintype (Legal (TurnRead.base P V (memoryAt ε)))]
    (he : 0 < ε) (he' : ε ≤ 1)
    (hm : ∀ (ω : AcceptedWord P) c, 0 ≤ ∑ i, ShiftRows.weights V.H ω i *
      ((X c).read.value (TurnRead.pick P V (memoryAt ε) he he' (ω,i)) : ℝ))

include he he' hm

omit [Fintype S] [Nonempty I] in
theorem emit_realizes : (lp).Realizes P := by
  intro x
  have hk : K₀ ≤ k₀ := Nat.le_add_left _ _
  obtain ⟨y,hy⟩ := picked (V := V) X Y hk he he' x (hm x)
  exact ⟨y,(program_correct (V := V) X Y K₀ _ _).mp hy⟩

omit [Fintype S] in
theorem emit_correct {μ : I → ℝ} {U : ℝ} (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hw : (lp).Bounded U R r L) (hr : Round X Y K₀ μ p ε) :
    (lp).Correct P μ p ε U R r L :=
  ⟨approximation (V := V) X Y K₀ (Nat.le_add_left _ _) he he' he.le hμ hs hm hr,hw⟩

end Grammar
end IntervalSums.Signed.Gram
