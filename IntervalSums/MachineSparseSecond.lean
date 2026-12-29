/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSparseDecode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A packet estimate for every admissible signed mixture -/
namespace IntervalSums.TurnRead.Physical.Build
open Finset Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z C : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)

local notation "Ω" => Legal (base P V k)

variable [Fintype (Legal (base P V k))] (B : C → Test (Choice P V k))
variable [Fintype Z] [Nonempty I] [DecidableEq A] (p : Mixed.Exponent)

local notation "R₀" => legalRanks (k := k) P V
local notation "L₀" => emissionsAt (k := k) P V
local notation "queryAt" => fun z => (P.addr z).index

def AnchorSecond (ν : I → ℝ) : Prop :=
  ∀ s : Ω → ℝ, Admissible P V m B s → ∀ w : Z → ℝ,
    Decoding P s L₀ w (localProxy P V μ hμ weighted m M R₀ w)
      (ε / 2 * Mixed.dual (queryAt) ν p w)

end
end IntervalSums.TurnRead.Physical.Build

namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Direct
  Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]
    [Fintype (Legal (base P V k))] [Fintype (Choice P V k)] [Fintype Z]
    [Fintype S] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)
    (T : ℕ → ℕ → ℚ) (hk : Full.cap m ≤ k)

open LegalPackets

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "α₀" => Mixed.alpha (fun z => (P.addr z).index)
local notation "D₀" => heights P V μ hμ false

variable [Nonempty I] [DecidableEq A] (p : Mixed.Exponent) (ν : I → ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hν : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1)
    (hprec : 96192 ≤ (2:ℝ)^m * ε)

include hε hε' hν hs hprec hk hn in
theorem anchor_second (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j)
    (hM : 0 < M) (hcase : AnchorCase (heights P V μ hμ weighted) ν p m M)
    (hK : m + Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    AnchorSecond (k := k) P V μ hμ weighted m M
      (fullMain (m := m) (M := M) (FramePlan.direct T) (Position.localGate (Position.ordinary T)))
      p ν := by
  letI : NeZero (Scale.digits ε) := ⟨hD.ne'⟩
  intro s h w
  let α := α₀ w
  let pr := LegalPackets.noProbe (k := k) (m := m) (M := M) P V μ hμ weighted hn α
  let e := LegalPackets.experiment (k := k) (m := m) (M := M) P V μ hμ weighted hn w α hK pr
  let ho := ordinary_records P V μ hμ weighted hn m M e.verify e.search T hk ht
  refine Enlarged.anchor_decoding e.plan.edges ho h hk μ hμ w p weighted hε hε' hn
    hν hs hM hprec hcase ?_
  refine LegalPackets.ordinary_payment (M := M) h w w α hK pr hD ho ?_
  exact LegalPackets.estimate (M := M) h w α hK pr ho (rankValue P V μ hμ weighted α)
    (LegalPackets.true_score_avg (k := k) (m := m) (M := M) P V μ hμ weighted hn w α hK pr)
    (fun H => H.sampled_rank_value)

end
end IntervalSums.TurnRead.Physical.Build.Closed
