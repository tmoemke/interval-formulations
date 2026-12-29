/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAll
public import IntervalSums.GramMarginalKeys
public import IntervalSums.GramDelivered
public import IntervalSums.GramMarginalRegion
public import IntervalSums.GramForwardClosed
public import IntervalSums.GramBatchUniform
public import IntervalSums.GramInputReadersPrint
public import IntervalSums.GramReadyWork
public import IntervalSums.GramInterpretClosed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Guarantees for the actual output of each printer

The work bound, size bound and forward inclusion for the entire hull
hold independently of the decoding estimate. That estimate is used
only in the last implication.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Direct Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Mixed Lower

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable {N L b c n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (s : Enumerate.Input S) (a : Enumerate.Input A)
    [Fintype A] [Fintype Z] [DecidableEq I] [DecidableEq S] [DecidableEq Z] [DecidableEq A]
    [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

local notation "V₀" => d.model ε q hn he he'
local notation "F₀" => d.modelPrices ε q hn he he'
local notation "t₀" => d.coords_eq ε q (d.matches ε q hn he he') hμ
local notation "m₀" => Upper.height 17 (1/(ε:ℝ))
local notation "k₀" => Grammar.memoryAt (ε:ℝ)
local notation "Tuple" => TurnRead.Choice P V₀ k₀
local notation "Nodes" => Grammar.Nodes n (V₀).H (Scale.digits ε) k₀ S
local notation "C₀" => Candidates.degree

variable [Fintype S] (v r : ℕ) (p : Exponent)

noncomputable section

def Result (P : Instance n A S I Z) (μ : I → ℝ) (p : Exponent) (ε : ℝ)
    (N L v r : ℕ) (B : Printed n A Z) (second : Prop) : Prop :=
  let U := Candidates.bound p n N (1/ε) (Time.D' C₀ 56)
  let R := Candidates.bound p n L (1/ε) (Grammar.workDegree C₀ readerPower v r)
  B.Bounded U R r L ∧ (Prod.fst '' B.region = Prod.fst '' jointHull P) ∧
    Covers (fun z => (P.addr z).index) μ p ε (jointHull P) B.region ∧
    (second → B.Correct P μ p ε U R r L)

section Local

local notation "M₀" => moment p n (1/(ε:ℝ))
variable (Q : FullPlan n (Upper.height 17 (1/(ε:ℝ))) (moment p n (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
    (g : FullGate n (Upper.height 17 (1/(ε:ℝ))) (moment p n (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))

theorem local_result (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L) (hmode : beta p n (1/(ε:ℝ)) ≤ Real.sqrt (1/(ε:ℝ)))
    (hcase : (weighted = true ∧ Anchor.AtMost M₀ p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m₀ ≤ 2^M₀))
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hg : ∀ t w, GateFit m₀ (g t w))
    (hcount : letI : DecidableEq Tuple := tupleEquality
              ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
                Counts P V₀ (fullMain Q g))
    (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1) :
    Result P μ p (ε:ℝ) N L v r
      (localPrint d ε q hn he he' hμ weighted s a Q g)
      (letI : DecidableEq Tuple := tupleEquality
       ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
         LocalSecond P V₀ μ hμ weighted m₀ M₀ (fullMain Q g) p) := by
  rw [localPrint_eq]
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Nodes := d.modelNodes ε q hn he he' k₀ s
  letI : DecidableEq Nodes := nodeEquality
  letI : DecidablePred (TurnRead.base P V₀ k₀).root := d.modelRoot ε q hn he he' k₀
  letI := fullAlphabet Q
  letI := fullEquality Q
  letI := localExtraAlphabet P μ d ε q hn he he' hμ weighted m₀ M₀ F₀
    (d.coords ε q weighted) (t₀ weighted)
  letI := localExtraEquality P μ d ε q hn he he' hμ weighted m₀ M₀ F₀
    (d.coords ε q weighted) (t₀ weighted)
  letI : Fintype (Legal (TurnRead.base P V₀ k₀)) :=
    TreeGram.acceptedFintype (TurnRead.base P V₀ k₀)
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have hQ := (one_le_div he₀).mpr he₁
  have hC : (Fintype.card (FullColumn Q ⊕ Extra m₀ M₀ P V₀ μ hμ weighted):ℝ) ≤ Candidates.bound p n N (1/(ε:ℝ)) C₀ := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.cast_le.mpr (Candidates.local_card P V₀ μ hμ weighted Q)).trans
      ((Candidates.degree_spec p n N ε S A I Z P V₀ μ hμ hn' hN hi hs ha hz he₀ he₁).1 hmode weighted)
  have hw := local_work d ε q hn he he' hμ weighted C₀ v r p Q g hn' hN hi hs ha hz hL hC hb ho hc hg
  have hb₀ := Grammar.emit_bounded (V := V₀) _ _ hn' hN he₀ he₁ hi hs ha hz hC hw
  have hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  have hf := localFeasible d ε q hn he he' hμ weighted hk he₀ he₁ Q g
    (fun t w => (hg t w).1)
  let X := localTests d ε q hn he he' hμ weighted Q g
  let Y := score (k := k₀) d ε q hn he he' weighted m₀ M₀
  have inside := forward (m := m₀) (M := M₀) d ε q hn he he' hμ weighted p X hk he₀ he₁ hμ' ht
      (by unfold Upper.moment; omega) (precision_at he₀ le_rfl hQ) hcase hf
  have counted : Counts P V₀ X := by
    unfold X
    rw [localTests_eq]
    exact Counts.extend P V₀ _ (hcount (_inst := inferInstance)) _
  refine ⟨hb₀,projection_eq P V₀ X Y hk counted inside,inside,?_⟩
  intro h₂
  apply Grammar.emit_correct (V := V₀) X Y he₀ he₁ hf hμ' ht hb₀
  exact localRound d ε q hn he he' hμ weighted hk p hμ' ht
    (precision_at he₀ le_rfl hQ) Q g (h₂ (_inst := inferInstance))

end Local

section Coded

local notation "M₀" => moment .infty n (1/(ε:ℝ))
variable (Q : CodedPlan n (Upper.height 17 (1/(ε:ℝ))) (moment .infty n (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
    (g : CodedGate n (Upper.height 17 (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))

theorem coded_result (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L) (hmode : logTwo (2*(1/(ε:ℝ))) ≤ 3 * rate p n (1/(ε:ℝ)))
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hg : ∀ t w j e, GateFit m₀ (g t w j e))
    (hcount : letI : DecidableEq Tuple := tupleEquality
              ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
                Counts P V₀ (codedMain Q g))
    (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1) :
    Result P μ p (ε:ℝ) N L v r
      (codedPrint d ε q hn he he' hμ s a Q g)
      (letI : DecidableEq Tuple := tupleEquality
       ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
         CodedSecond P V₀ μ hμ m₀ M₀ (codedMain Q g) p) := by
  rw [codedPrint_eq]
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Nodes := d.modelNodes ε q hn he he' k₀ s
  letI : DecidableEq Nodes := nodeEquality
  letI : DecidablePred (TurnRead.base P V₀ k₀).root := d.modelRoot ε q hn he he' k₀
  letI := codedAlphabet Q
  letI := codedEquality Q
  letI := codedExtraAlphabet P μ d ε q hn he he' hμ m₀ M₀ F₀
    (d.coords ε q false) (t₀ false)
  letI := codedExtraEquality P μ d ε q hn he he' hμ m₀ M₀ F₀
    (d.coords ε q false) (t₀ false)
  letI : Fintype (Legal (TurnRead.base P V₀ k₀)) :=
    TreeGram.acceptedFintype (TurnRead.base P V₀ k₀)
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have hQ := (one_le_div he₀).mpr he₁
  have hC : (Fintype.card (CodedColumn Q ⊕ CompressedExtra P V₀ μ hμ m₀ M₀):ℝ) ≤ Candidates.bound p n N (1/(ε:ℝ)) C₀ := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.cast_le.mpr (Candidates.coded_card P V₀ μ hμ Q)).trans
      ((Candidates.degree_spec p n N ε S A I Z P V₀ μ hμ hn' hN hi hs ha hz he₀ he₁).2 hmode)
  have hw := coded_work d ε q hn he he' hμ C₀ v r p Q g hn' hN hi hs ha hz hL hC hb ho hc hg
  have hb₀ := Grammar.emit_bounded (V := V₀) _ _ hn' hN he₀ he₁ hi hs ha hz hC hw
  have hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  have hf := codedFeasible d ε q hn he he' hμ hk he₀ he₁ Q g
    (fun t w j e => (hg t w j e).1)
  let X := codedTests d ε q hn he he' hμ Q g
  let Y := score (k := k₀) d ε q hn he he' false m₀ M₀
  have hu := weightedCase_spec .infty n (zero_lt_one.trans_le hQ) (cover 17 hQ)
  have hu' := (hu.resolve_left (by simp [weightedCase])).2
  have inside := forward (m := m₀) (M := M₀) d ε q hn he he' hμ false p X hk he₀ he₁ hμ' ht
      (by unfold Upper.moment; omega) (precision_at he₀ le_rfl hQ) (.inr ⟨rfl,hu'⟩) hf
  have counted : Counts P V₀ X := by
    unfold X
    rw [codedTests_eq]
    exact Counts.extend P V₀ _ (hcount (_inst := inferInstance)) _
  refine ⟨hb₀,projection_eq P V₀ X Y hk counted inside,inside,?_⟩
  intro h₂
  apply Grammar.emit_correct (V := V₀) X Y he₀ he₁ hf hμ' ht hb₀
  exact codedRound d ε q hn he he' hμ hk p hμ' ht
    (precision_at he₀ le_rfl hQ) Q g hu' (by unfold Upper.height; omega) (h₂ (_inst := inferInstance))

end Coded

end
end IntervalSums.TurnRead.Physical.Build.Closed
