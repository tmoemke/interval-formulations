/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalKeys
public import IntervalSums.ArmPresenceEdge
public import IntervalSums.PacketVerifierScaleEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arm cells and scales through an arbitrary legal join

The common state fixes the final turn. A child arm is active exactly
when its parent slot is active and the turn selects that child. Hence
two realizations with a common parent key agree on presence, both
endpoint cells and the scale pair, up to the meeting block.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged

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

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)
local notation "trees" => fun ω : Ω => ω.val
local notation "G₀" => base P V k
local notation "N₀" => CatalogueData.Note m M Ω
local notation "U₀" => Decorated.State n V.H (Scale.digits ε) S (Fin (2^k))

open Decorated RankData

local notation "site" => legalPlacement P V μ hμ mode hn m

theorem legal_arm (hk : 0 < k) {v p : Tuple} {ω : Ω} (hv : labelled P V v ω)
    (hp : 0 < ω.val.count p) (child : (kids p).Has (src v)) (w a : Key n m M)
    (hw : w.1 = (site v).choose M ω) (ha : a.1 = (site p).choose M ω) :
    Cuts.ArmPresence (childBit P V v) (site v) w (site p) a ∧
    ∀ s, Cuts.beforeMeeting s → Placement.enabled w.1 s →
      Cuts.pathScales (site v) w s = Cuts.pathScales (site p) a (Cuts.upSlot s) := by
  obtain ⟨hl',hu,hl,hh⟩ := (Schedule.occupied (carries k) ω.property.2 hp child).1 hv.2
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  obtain ⟨r',hr',hX'⟩ := legal_selected P V m p ω ⟨hp,hl'⟩
  have h := hX'.trans hX.symm
  have hx := r.parent r' h hu hl (Nat.succ_le_succ hh)
  have hb : childBit P V v = r.x%2 := by
    rw [childBit,legal_memory P V v ω hv r hX]
    simpa using Turns.suffix (K := k) (k := 1) hk r.x
  let d := heights P V μ hμ mode
  let f := legalNode P V m v
  let g := legalNode P V m p
  rw [hb]
  exact ⟨⟨Cuts.arm_parent_iff f g d hn r r' hr hr' w a hw ha h hu hx,
    Cuts.arm_cells_eq f g d hn r r' hr hr' w a hw ha h hu hx⟩,
    Cuts.arm_scales f g d hn r r' hr hr' w a hw ha h hu hx⟩

def AgreeArm (v : Tuple) (w : Key n m M) (z : Tuple) (l : Key n m M) : Prop :=
  Cuts.ArmAgree (site v) w (site z) l ∧
    ∀ s, Cuts.beforeMeeting s → Placement.enabled w.1 s →
      Cuts.pathScales (site v) w s = Cuts.pathScales (site z) l s

theorem common_arm (hk : 0 < k) {v p z : Tuple} {ω ν : Ω} (hv : labelled P V v ω)
    (hp : 0 < ω.val.count p) (hz : 0 < ν.val.count z) (hp' : 0 < ν.val.count p)
    (child : (kids p).Has (src v)) (hs : src z = src v)
    (w a l : Key n m M) (hw : w.1 = (site v).choose M ω) (ha : a.1 = (site p).choose M ω)
    (hl : l.1 = (site z).choose M ν) (ha' : a.1 = (site p).choose M ν) :
    AgreeArm (μ := μ) (hμ := hμ) (mode := mode) (hn := hn) v w z l := by
  obtain ⟨h,h₁⟩ := legal_arm hk hv hp child w a hw ha
  have hz' : labelled P V z ν := ⟨hz,by rw [hs]; exact hv.2⟩
  obtain ⟨g,h₂⟩ := legal_arm hk hz' hp' (by rwa [hs]) l a hl ha'
  have hb : childBit P V z = childBit P V v := by rw [childBit,childBit,hs]
  rw [hb] at g
  have e := h.agree g
  exact ⟨e,fun s h₀ he => (h₁ s h₀ he).trans (h₂ s h₀ ((e.enabled s h₀).mp he)).symm⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed
