/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramFiniteInput
public import IntervalSums.GramGeoPackets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness of the rational LP printed from the input

The two packet estimates now hold for all admissible signed mixtures.
Thus the printed matrix works simultaneously for every objective.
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

omit [Fintype A] [DecidableEq I] [DecidableEq Z] [DecidablePred P.initial] [DecidablePred P.final] in
theorem packet_bound : PacketBound d ε q hn he he' hμ s a p := by
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
  have hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  have hD : 0 < Scale.digits (ε:ℝ) :=
    Scale.digits_pos (by exact_mod_cast he) (by exact_mod_cast he')
  unfold PacketBound
  dsimp only
  split
  · intro inst
    exact ordinary_packets P V₀ μ hμ _ hn m₀ _ _ hk (t₀ _) le_rfl hD
  · intro inst
    exact compressed_packets P V₀ μ hμ hn m₀ _ _ hk (t₀ false) le_rfl hD

theorem printLP_correct (v r : ℕ) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1) :
    (printLP d ε q hn he he' hμ s a p).Correct P μ p.real ε
      (Candidates.bound p.real n N (1/(ε:ℝ)) (Time.D' C₀ 56))
      (Candidates.bound p.real n L (1/(ε:ℝ)) (Grammar.workDegree C₀ readerPower v r)) r L :=
  printLP_of_packets d ε q hn he he' hμ s a p v r hn' hN hi hs ha hz hL hb ho hc hμ' ht
    (packet_bound d ε q hn he he' hμ s a p)

/-- Semantic statement for the actual matrix. The size of an oracle
answer is immaterial here, since a fixed finite set of rational
arguments always has a finite maximum answer length. -/
theorem printLP_formulation (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1) :
    let B := printLP d ε q hn he he' hμ s a p
    Approx (fun z => (P.addr z).index) μ p.real ε (jointHull P) B.region ∧
    Prod.fst '' B.region = Prod.fst '' jointHull P ∧
    (B.size : ℝ) ≤ Candidates.bound p.real n N (1/(ε:ℝ)) (Time.D' C₀ 56) := by
  obtain ⟨b,hb⟩ := d.toData.size_exists ε
  obtain ⟨c,ho⟩ := d.toData.oracle_exists b (Fintype.card I)
  have hc : c ≤ (N+c)^1 := by rw [pow_one]; exact Nat.le_add_left _ _
  have hr := printLP_result d ε q hn he he' hμ s a p 1 1 hn' hN hi hs ha hz
    (Nat.le_add_right N c) hb ho hc hμ' ht
  have hd := packet_decodes d ε q hn he he' hμ s a p hμ' ht
    (packet_bound d ε q hn he he' hμ s a p)
  have hcorrect := hr.2.2.2 hd
  exact ⟨hcorrect.1,hr.2.1,hcorrect.2.1⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed
