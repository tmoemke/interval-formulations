/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramProof
public import IntervalSums.GramLegalScoreCriterion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single weighted score estimate suffices for the printed matrix

The printer supplies the required turn memory and positive precision.
The estimate is needed only for a mixture with a negative coefficient
in the selected branch. The local experiments can be chosen after the
objective is known.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Mixed Lower

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable {N L b c n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (s : Enumerate.Input S) (a : Enumerate.Input A)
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


variable (p : Parameters.Power)

noncomputable section

variable [Fintype S]

def ScoreBound : Prop :=
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
  let hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  let M := moment p.real n (1/(ε:ℝ))
  let M' := moment .infty n (1/(ε:ℝ))
  let w := Parameters.useMass p n (1/ε)
  if Parameters.useLocal p n (1/ε) then
    ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
      OrdinaryScores (k := k₀) P V₀ μ hμ w hn m₀ M (d.coords ε q w) hk (t₀ w)
  else
    ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
      CompressedScores (k := k₀) P V₀ μ hμ hn m₀ M' (d.coords ε q false) hk (t₀ false)

omit [Fintype A] [DecidableEq I] [DecidableEq Z] [DecidablePred P.initial] [DecidablePred P.final] in
theorem packet_of_scores (h : ScoreBound d ε q hn he he' hμ s a p) :
    PacketBound d ε q hn he he' hμ s a p := by
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
  have hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  have hD : 0 < Scale.digits (ε:ℝ) :=
    Scale.digits_pos (by exact_mod_cast he) (by exact_mod_cast he')
  unfold ScoreBound at h
  unfold PacketBound
  dsimp only at h ⊢
  split at h
  · next hb =>
    rw [if_pos hb]
    intro inst
    exact ordinary_of_scores P V₀ μ hμ _ hn m₀ _ _ hk (t₀ _) le_rfl hD (h (_inst := inst))
  · next hb =>
    rw [if_neg hb]
    intro inst
    exact compressed_of_scores P V₀ μ hμ hn m₀ _ _ hk (t₀ false) le_rfl hD (h (_inst := inst))

theorem printLP_of_scores (v r : ℕ) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1)
    (h : ScoreBound d ε q hn he he' hμ s a p) :
    (printLP d ε q hn he he' hμ s a p).Correct P μ p.real ε
      (Candidates.bound p.real n N (1/(ε:ℝ)) (Time.D' C₀ 56))
      (Candidates.bound p.real n L (1/(ε:ℝ)) (Grammar.workDegree C₀ readerPower v r)) r L :=
  printLP_of_packets d ε q hn he he' hμ s a p v r hn' hN hi hs ha hz hL hb ho hc hμ' ht
    (packet_of_scores d ε q hn he he' hμ s a p h)

end
end IntervalSums.TurnRead.Physical.Build.Closed
