/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSparseRound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Accuracy and structural size of the ordinary branch with new norm weights -/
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

variable [Fintype S] (v : ℕ) (p : Exponent)

noncomputable section

local notation "M₀" => moment p n (1/(ε:ℝ))
variable (Q : FullPlan n (Upper.height 17 (1/(ε:ℝ))) (moment p n (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
    (g : FullGate n (Upper.height 17 (1/(ε:ℝ))) (moment p n (1/(ε:ℝ))) (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))

theorem anchor_local_result (ν : I → ℝ) (u : Exponent) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L) (hmode : beta p n (1/(ε:ℝ)) ≤ Real.sqrt (1/(ε:ℝ)))
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hg : ∀ t w, GateFit m₀ (g t w))
    (hν : ∀ i, 0 < ν i) (ht : ∑ i, ν i = 1)
    (h₂ : letI : DecidableEq Tuple := tupleEquality
          letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
          ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
            AnchorSecond P V₀ μ hμ weighted m₀ M₀ (fullMain Q g) u ν) :
    let B := localPrint d ε q hn he he' hμ weighted s a Q g
    Approx (fun z => (P.addr z).index) ν u ε (jointHull P) B.region ∧
      (B.size:ℝ) ≤ Candidates.bound p n N (1/(ε:ℝ)) (Time.D' C₀ 56) := by
  dsimp only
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
  have hw := local_work d ε q hn he he' hμ weighted C₀ v 1 p Q g hn' hN hi hs ha hz hL hC hb ho hc hg
  have hb₀ := Grammar.emit_bounded (V := V₀) _ _ hn' hN he₀ he₁ hi hs ha hz hC hw
  have hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  have hf := localFeasible d ε q hn he he' hμ weighted hk he₀ he₁ Q g
    (fun t w => (hg t w).1)
  let X := localTests d ε q hn he he' hμ weighted Q g
  let Y := score (k := k₀) d ε q hn he he' weighted m₀ M₀
  have hh := Grammar.emit_correct (V := V₀) (p := u) X Y he₀ he₁ hf hν ht hb₀
    (AnchorProof.localRound d ε q hn he he' hμ weighted hk u ν hν ht
      (precision_at he₀ le_rfl hQ) Q g (h₂ (_inst := inferInstance)))
  exact ⟨hh.1,hh.2.1⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed
