/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalArmPath
public import IntervalSums.GramLegalMeeting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact arm widths in every witnessed packet tree

Both endpoints lift to the unique owner at the meeting height. The
ordinary split test there decides presence. If the test succeeds, the
two arms read the same scales at the meeting. Transporting them back
identifies the width billed by the source in the projected tree.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Decorated RankData Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

namespace PacketExperiment

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "plan" => e.withKeys.plan
local notation "v₀" => (plan).proj.tuple

theorem saved_reads (hk : Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    (plan).ReadsWidths e.savedKey := by
  apply (plan).reads_of_splits hk hD e.savedKey e.savedKey_witness
  intro x hx hw t ht hl a u d hret p hp ho
  have hd : 0 < d.val := (hret.resolve_left (by simp)).1
  have kt := e.saved_local hw ht hl
  have kp := e.saved_local hw hp ho.1
  have hs := kt.switch_iff hk d a rfl hd
  obtain ⟨hlift,hlift'⟩ := e.saved_endpoint hk hx hw d a a hd ht hl rfl rfl hp ho
  have hm := kp.meeting_iff hD u d a a ho.2.1 hd
  refine ⟨hs.trans (hlift.trans hm),?_⟩
  intro hc j hj hjl hju hjo hjd
  obtain ⟨hback,hback'⟩ := e.saved_endpoint hk hx hw d (!a) a hd hj hjl hju hjd hp hjo
  have h₁ := hm.mpr hc
  have h₂ := (kp.meeting_iff hD u d (!a) a ho.2.1 hd).mpr hc
  have he := kp.meeting_scales d a a h₁
  rw [Cuts.other_armSlot] at he
  have ht' := hlift.mpr h₁
  have hj' := hback.mpr h₂
  exact ⟨hj',(kt.switch_scales d a ht').symm.trans
    ((hlift' ht').trans (he.trans (hback' hj').symm))⟩

theorem saved_widths (hk : Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    (plan).HasWidths :=
  PacketPlan.ReadsWidths.hasWidths (plan) (e.saved_reads hk hD)

/-- The same enlarged tuples work simultaneously for every fee function. -/
theorem saved_tally (hk : Full.cap m ≤ k) (hD : 0 < Scale.digits ε) (F : Fee n m) :
    ∃ f : (plan).T → ℝ, ∀ x : Flow.Tree (plan).T, (plan).system.Accepted x →
      Witnessed (plan).draws x → x.total f =
        Site.tally (projectedRanks (plan).proj x) (heights P V μ hμ mode) M F :=
  (plan).additive hk (e.saved_widths hk hD) F

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
