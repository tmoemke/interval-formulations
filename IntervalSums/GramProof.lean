/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramComplete
public import IntervalSums.GramPacketCriterion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A sufficient packet estimate for the actual rational matrix

The sampler is allowed to depend on the objective. All choices of the
printer, including the comparison regime and the header tests, remain
fixed while the proof chooses that sampler.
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

def PacketBound : Prop :=
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
  let hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  let M := moment p.real n (1/(ε:ℝ))
  let M' := moment .infty n (1/(ε:ℝ))
  let w := Parameters.useMass p n (1/ε)
  if Parameters.useLocal p n (1/ε) then
    ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
      OrdinaryPackets (k := k₀) P V₀ μ hμ w hn m₀ M (d.coords ε q w) hk (t₀ w)
  else
    ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
      CompressedPackets (k := k₀) P V₀ μ hμ hn m₀ M' (d.coords ε q false) hk (t₀ false)

omit [Fintype A] [DecidableEq I] [DecidableEq Z] [DecidablePred P.initial] [DecidablePred P.final] in
theorem packet_decodes (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1)
    (h : PacketBound d ε q hn he he' hμ s a p) :
    Decodes d ε q hn he he' hμ p := by
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
  have hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have hQ := (one_le_div he₀).mpr he₁
  have hprec := precision_at he₀ le_rfl hQ
  unfold PacketBound at h
  unfold Decodes
  dsimp only at h ⊢
  split at h
  · next hb =>
    rw [if_pos hb]
    have hpos : (0:ℚ) < 1/ε := by positivity
    have hx : ((1/ε:ℚ):ℝ) ≤ (2:ℝ)^m₀ := by
      rw [Rat.cast_div,Rat.cast_one]
      exact cover 17 hQ
    have hc := Parameters.mass_spec p n hpos hx
    rw [Rat.cast_div,Rat.cast_one] at hc
    intro inst
    exact ordinary_second P V₀ μ hμ _ hn m₀ _ _ hk p.real he₀ he₁ hμ' ht hprec
      (t₀ _) (by unfold Upper.moment; omega) hc (h (_inst := inst))
  · next hb =>
    rw [if_neg hb]
    have hu := weightedCase_spec .infty n (zero_lt_one.trans_le hQ) (cover 17 hQ)
    have hu' := (hu.resolve_left (by simp [weightedCase])).2
    intro inst
    exact compressed_second P V₀ μ hμ hn m₀ _ _ hk p.real he₀ he₁ hμ' ht hprec
      (t₀ false) (by unfold Upper.height; omega) hu' (h (_inst := inst))

variable [Fintype S]

theorem printLP_of_packets (v r : ℕ) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1)
    (h : PacketBound d ε q hn he he' hμ s a p) :
    (printLP d ε q hn he he' hμ s a p).Correct P μ p.real ε
      (Candidates.bound p.real n N (1/(ε:ℝ)) (Time.D' C₀ 56))
      (Candidates.bound p.real n L (1/(ε:ℝ)) (Grammar.workDegree C₀ readerPower v r)) r L :=
  (printLP_result d ε q hn he he' hμ s a p v r hn' hN hi hs ha hz hL hb ho hc hμ' ht).2.2.2
    (packet_decodes d ε q hn he he' hμ s a p hμ' ht h)

end
end IntervalSums.TurnRead.Physical.Build.Closed
