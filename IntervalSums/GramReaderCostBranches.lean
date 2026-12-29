/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderCostProgram
public import IntervalSums.GramReaderCostGrammar
public import IntervalSums.GramReaderCostVisits
public import IntervalSums.GramReaderCostWidth
public import IntervalSums.GramReaderCostBatch
public import IntervalSums.GramBatchUniform
public import IntervalSums.GramInputReadersPrint
public import IntervalSums.GramReadyInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two rational printer branches with the complete table charge

The common `ReaderCost.Run` accounts for candidate generation, all
reader tables, two scans per potential tensor lookup, and the original
Gram computation. The emitted table is compared to the output of the
actual branch, using the very same finite input alphabets.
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


local notation "R₀" => Candidates.bound p n L (1/(ε:ℝ)) (Time.D' C₀ (ReaderCost.power readerPower v 358 r))
local notation "W₀" => ReaderCost.width n (Fintype.card I) (Fintype.card Z) (V₀).H L b c m₀
local notation "G₀" => ReaderCost.grammarVisits d ε q he he' s a k₀

section Budget
variable {J E : Type} [Fintype (J ⊕ E)] [DecidableEq (J ⊕ E)]
    [Fintype (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ)))]
    [DecidableEq (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ)))]
    [Fintype (Grammar.Nodes n (d.model ε q hn he he').H (Scale.digits ε) (Grammar.memoryAt (ε:ℝ)) S)]
    [DecidableEq (Grammar.Nodes n (d.model ε q hn he he').H (Scale.digits ε) (Grammar.memoryAt (ε:ℝ)) S)]
    [DecidablePred (TurnRead.base P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))).root]

local notation "B₀" => Time.B n N (ε:ℝ) p C₀ + L

omit [DecidableEq I] [DecidablePred P.initial] [DecidablePred P.final] in
private theorem assembled (t : Exponent) (batch : ℕ) (main : J → ℕ)
    (X : (J ⊕ E) → Test Tuple) (Y : Z → Test Tuple)
    (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (hc : c ≤ L^v) (hbL : b ≤ L)
    (hC : Nat.card (J ⊕ E) ≤ batch)
    (hp : (batch:ℝ) ≤ Candidates.bound p n N (1/(ε:ℝ)) C₀)
    (hj : let M := moment t n (1/(ε:ℝ))
          Allowance (B₀) n (V₀).H m₀ → 1024 ≤ B₀ → Enumerate.Within (B₀) M 4 →
            ∀ j, Enumerate.Within (B₀) (main j) 156)
    (hd : let q₀ := 2^Gram.exponent (B₀) n (Fintype.card Z) m₀ readerPower c
          Allowance (B₀) n (V₀).H m₀ →
            ∃ g, Limits m₀ c g q₀ ∧ (∀ i, Ready (B₀) readerPower g q₀ (X i)) ∧
              ∀ z, Ready (B₀) readerPower g q₀ (Y z)) :
    ReaderCost.Run (V := V₀) X Y
      (ReaderCost.visits n (V₀).H m₀ (moment t n (1/(ε:ℝ))) main)
      (G₀ + batch * ReaderCost.proposal n (V₀).H m₀ (moment t n (1/(ε:ℝ)))) (W₀ (moment t n (1/(ε:ℝ)))) L r R₀ := by
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have hB := (Time.enumeration n N ε p C₀).trans (Nat.le_add_right _ L)
  have res := Grammar.resources_sq V₀ he₀ he₁ (by omega) (by omega) (by omega) (by omega) hB
  have hl : L ≤ B₀ := Nat.le_add_left _ _
  have hM := ReaderCost.moment_le res.toAllowance t ((one_le_div he₀).mpr he₁)
  have hw : Enumerate.Within (B₀) c v := hc.trans (Nat.pow_le_pow_left hl _)
  have hx := ReaderCost.width_le res.toAllowance res.large hM res.inputs res.addresses hl hbL hw
    (d.plan_height ε q (d.matches ε q hn he he') hb)
    ((Grammar.height_le_exponent he₀ he₁).trans hb.accuracy.precision_bits)
  have hu : batch ≤ B₀ :=
    (Nat.cast_le.mp (hp.trans (Time.columns n N ε p C₀))).trans (Nat.le_add_right _ L)
  have hg := ReaderCost.grammar_le d ε q he he' s a (d.matches ε q hn he he') res
    (by omega) (by omega) (by omega) hB
  rw [Nat.card_eq_fintype_card] at hC
  exact ReaderCost.run (V := V₀) X Y _ res hl hx
    (Enumerate.Within.raise res.toAllowance.two
      (hg.add res.toAllowance.two ((Enumerate.Within.one hu).mul
        (ReaderCost.proposal_le res.toAllowance res.large hM))) (by decide))
    (hC.trans hu) hw
    (ReaderCost.visits_le res.toAllowance res.large hM (hj res.toAllowance res.large hM))
    (hd res.toAllowance) (fun _ => Time.cost_le p C₀ _ hn' hN he₀ he₁ hL)

end Budget

section Local

local notation "M₀" => moment p n (1/(ε:ℝ))
variable (Q : FullPlan n (Upper.height 17 (1/(ε:ℝ))) (moment p n (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
    (g : FullGate n (Upper.height 17 (1/(ε:ℝ))) (moment p n (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))

def localEstimate (L b c : ℕ) (lp : Printed n A Z) : Prop :=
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
  let X := localTests d ε q hn he he' hμ weighted Q g
  let Y := score (k := k₀) d ε q hn he he' weighted m₀ M₀
  let batch := Candidates.localBatch P V₀ μ hμ weighted (Tuple) m₀ M₀ 16
  lp = Grammar.emit X Y (Full.cap m₀) ∧
    ReaderCost.Generation (Extra m₀ M₀ P V₀ μ hμ weighted)
      (fun j : (Tuple) × Uniform.FullKey n m₀ M₀ 16 => Q j.1 j.2) batch ∧
    ReaderCost.Run (V := V₀) X Y (ReaderCost.visits n (V₀).H m₀ M₀ (ReaderCost.ordinary Q))
      (G₀ + batch * ReaderCost.proposal n (V₀).H m₀ M₀)
      (ReaderCost.width n (Fintype.card I) (Fintype.card Z) (V₀).H L b c m₀ M₀) L r
      (Candidates.bound p n L (1/(ε:ℝ)) (Time.D' C₀ (ReaderCost.power readerPower v 358 r)))

theorem local_estimate (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L) (hmode : beta p n (1/(ε:ℝ)) ≤ Real.sqrt (1/(ε:ℝ)))
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hg : ∀ t w, GateFit m₀ (g t w))
    (hbL : b ≤ L) (hshort : ∀ t w, ReaderCost.Short (Q t w)) :
    localEstimate d ε q hn he he' hμ weighted s a v r p Q g L b c
      (localPrint d ε q hn he he' hμ weighted s a Q g) := by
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
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  refine ⟨rfl,ReaderCost.generation _ _ (Candidates.local_members m₀ M₀ P V₀ μ hμ weighted),?_⟩
  exact assembled d ε q hn he he' s a v r p p _ (ReaderCost.ordinary Q)
    (localTests d ε q hn he he' hμ weighted Q g) (score d ε q hn he he' weighted m₀ M₀)
    hn' hN hi hs ha hz hL hb hc hbL (Candidates.local_card P V₀ μ hμ weighted Q)
    ((Candidates.degree_spec p n N ε S A I Z P V₀ μ hμ hn' hN hi hs ha hz he₀ he₁).1 hmode weighted)
    (fun h hB hM => ReaderCost.ordinary_le h hB hM Q hshort)
    (fun h => local_ready d ε q hn he he' hμ weighted Q g hb ho h hg)

end Local

section Coded

local notation "M₀" => moment .infty n (1/(ε:ℝ))
variable (Q : CodedPlan n (Upper.height 17 (1/(ε:ℝ))) (moment .infty n (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
    (g : CodedGate n (Upper.height 17 (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))

def codedEstimate (L b c : ℕ) (lp : Printed n A Z) : Prop :=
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
  let X := codedTests d ε q hn he he' hμ Q g
  let Y := score (k := k₀) d ε q hn he he' false m₀ M₀
  let batch := Candidates.codedBatch P V₀ μ hμ (Tuple) m₀ M₀ 16
  lp = Grammar.emit X Y (Full.cap m₀) ∧
    ReaderCost.Generation (CompressedExtra P V₀ μ hμ m₀ M₀)
      (fun j : Candidates.Scripts n m₀ 16 × (Tuple) × Uniform.Skeleton n m₀ 16 =>
        Q j.2.1 j.2.2) batch ∧
    ReaderCost.Run (V := V₀) X Y (ReaderCost.visits n (V₀).H m₀ M₀ (ReaderCost.compressed Q))
      (G₀ + batch * ReaderCost.proposal n (V₀).H m₀ M₀)
      (ReaderCost.width n (Fintype.card I) (Fintype.card Z) (V₀).H L b c m₀ M₀) L r
      (Candidates.bound p n L (1/(ε:ℝ)) (Time.D' C₀ (ReaderCost.power readerPower v 358 r)))

theorem coded_estimate (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L) (hmode : logTwo (2*(1/(ε:ℝ))) ≤ 3 * rate p n (1/(ε:ℝ)))
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hg : ∀ t w j e, GateFit m₀ (g t w j e))
    (hbL : b ≤ L) (hshort : ∀ t w, ReaderCost.Short (Q t w)) :
    codedEstimate d ε q hn he he' hμ s a v r p Q g L b c
      (codedPrint d ε q hn he he' hμ s a Q g) := by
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
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  refine ⟨rfl,ReaderCost.generation _ _ (Candidates.coded_members m₀ M₀ P V₀ μ hμ),?_⟩
  exact assembled d ε q hn he he' s a v r p .infty _ (ReaderCost.compressed Q)
    (codedTests d ε q hn he he' hμ Q g) (score d ε q hn he he' false m₀ M₀)
    hn' hN hi hs ha hz hL hb hc hbL (Candidates.coded_card P V₀ μ hμ Q)
    ((Candidates.degree_spec p n N ε S A I Z P V₀ μ hμ hn' hN hi hs ha hz he₀ he₁).2 hmode)
    (fun h hB hM => ReaderCost.compressed_le h hB hM Q hshort)
    (fun h => coded_ready d ε q hn he he' hμ Q g hb ho h hg)

end Coded

end
end IntervalSums.TurnRead.Physical.Build.Closed
