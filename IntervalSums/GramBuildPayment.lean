/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildOrigin
public import IntervalSums.GramBuildRecover

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Payments for the legal packet experiment

The private draw remembers its full catalogue location. The seed in this
location agrees with the seed on the source port. Thus the original plan,
with the same labels used in the score estimate, has fresh marks and
correct compressed widths.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

noncomputable section

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

variable {n k m M : ℕ} {S A I Z W C : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}
    [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype Z] [Fintype W]
    {B : C → Test (Choice P V k)} {s : Legal (TurnRead.base P V k) → ℝ}
    (h : Admissible P V m B s) (w : Z → ℝ)

local notation "trees" => fun ω : Legal (TurnRead.base P V k) => ω.val
local notation "α₀" => Mixed.alpha (fun z => (P.addr z).index) w
local notation "D₀" => heights P V μ hμ false

section General
variable (weight : Z → ℝ) (α : I → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ mode hn α v w z W)

local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ mode hn α)
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ mode hn α W
local notation "e₀" => experiment (k := k) (m := m) (M := M) P V μ hμ mode hn weight α hk probe
local notation "plan" => (e₀).plan

def retained : (e₀).Retained where
  scan t := (show fullTuple from t).2.2.2.2.location
  correct t ω ht := by
    let a : fullTuple := t
    let p := a.2.2.2.2
    have hp := experiment_witness (k := k) (m := m) (M := M) P V μ hμ mode hn
      weight α hk probe ω a ht
    have hs : (e₀).seedAt t = p.seed :=
      congrArg (fun u => u.2.1.1) (Option.some.inj (hp.port .source _ rfl))
    change p.location = ⟨a.1,(e₀).seedAt t,(cat).pick ω a.1 ((e₀).seedAt t)⟩
    rw [hs,hp.tuple]
    exact congrArg (fun j => (⟨p.tuple,p.seed,j⟩ : (e₀).Scan)) hp.key

theorem fresh_marks (hD : 0 < Scale.digits ε)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => ((cat).layout trees).records ω j)) :
    MarkPool.Fresh (feasible (plan).edges ho h).law (projectedRanks (plan).proj)
      (e₀).seed (heights P V μ hμ mode) :=
  (plan).fresh (e₀).seed ho h (e₀).uniform
    ((retained (M := M) weight α hk probe).marks hk hD)

theorem saved_widths (hD : 0 < Scale.digits ε) : (plan).HasWidths :=
  (retained (M := M) weight α hk probe).widths (by omega) hD

end General

section Ordinary
variable {weighted : Bool} (weight : Z → ℝ) (α : I → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W)

local notation "e₀" => experiment (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe
local notation "plan" => (e₀).plan
local notation "layout" =>
  (legalInstall P V μ hμ weighted hn m M (plan).verify (plan).search).catalogue.layout trees

theorem ordinary_payment (hD : 0 < Scale.digits ε)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hs : ScoreEstimate h w (plan) ho (e₀).seed (rankValue P V μ hμ weighted α₀)) :
    LocalPayment h w (plan) ho :=
  LocalPayment.of_fresh h w (plan) ho (by omega) (e₀).seed
    (fresh_marks (M := M) h weight α hk probe hD ho) hs

end Ordinary

section Compressed
variable (b : Site.CoverSeed n m) (weight : Z → ℝ) (α : I → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v u z, probeAt (k := k) (m := m) (M := M) P V μ hμ
      (.coded (Site.rule (heights P V μ hμ false) (Mixed.alpha (fun z => (P.addr z).index) w) b))
      hn α v u z W)

local notation "code" => EndpointMode.coded (Site.rule D₀ α₀ b)
local notation "e₀" => experiment (k := k) (m := m) (M := M) P V μ hμ code hn weight α hk probe
local notation "plan" => (e₀).plan
local notation "layout" =>
  (legalInstall P V μ hμ code hn m M (plan).verify (plan).search).catalogue.layout trees

theorem compressed_payment (hD : 0 < Scale.digits ε)
    (ho : ∀ j, Observable (measurements P V B) (fun ω => (layout).records ω j))
    (hs : ScoreEstimate h w (plan) ho (e₀).seed (codedValue P V μ hμ α₀ b)) :
    CodedPayment h w b (plan) ho :=
  CodedPayment.of_fresh_widths h w b (plan) ho (by omega)
    (saved_widths (M := M) weight α hk probe hD) (e₀).seed
    (fresh_marks (M := M) h weight α hk probe hD ho) hs

end Compressed
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
