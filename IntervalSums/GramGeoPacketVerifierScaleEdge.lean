/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierScaleEdge
public import IntervalSums.GramGeoPacketVerifierTerminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Both scale exponents over the verification arms
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (α : I → ℝ)
    (b : PhysicalSeeds m M)

local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "monitorAt" => watch P V μ hμ weighted hn α
local notation "siteAt" => (fun v : Choice P V k => placement P V v μ hμ weighted hn m)
local notation "positive" => at_pick P V μ hμ weighted hn α b
local notation "tags" => obs P V (cat) b

theorem arm_scale_pair (v p : Choice P V k) (x : Legal (TurnRead.base P V k))
    (hv : 0 < (trees x).count v) (hp : 0 < (trees x).count p) (child : (kids p).Has (src v))
    (l : (cat).Key p b) (hh : l = (cat).pick x p b)
    (s : Fin 16 × Route m) (hs : Cuts.beforeMeeting s)
    (hen : Placement.enabled ((cat).pick x v b).1 s) :
    Cuts.pathScales (siteAt v) (((cat).pick x v b).1,b) s =
      Cuts.pathScales (siteAt p) (l.1,b) (Cuts.upSlot s) := by
  let j := (cat).pick x v b
  have ha := positive x p hp
  rw [← hh] at ha
  obtain ⟨⟨_,hw⟩,_⟩ := (present_iff P V μ hμ weighted hn α v (j.1,b) j.2 x).mp
    (positive x v hv)
  obtain ⟨⟨_,hw'⟩,_⟩ := (present_iff P V μ hμ weighted hn α p (l.1,b) l.2 x).mp ha
  have hc := here_of_slot P V μ hμ weighted hn v (j.1,b) x hw ⟨s,hen⟩
  obtain ⟨hl',hu,hl,hhi⟩ := (Schedule.occupied (carries k) x.property.2 hp child).1 hc.2
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v x hc
  obtain ⟨r',hr',hX'⟩ := legal_selected P V m p x ⟨hp,hl'⟩
  have h := hX'.trans hX.symm
  have hx := r.parent r' h hu hl (Nat.succ_le_succ hhi)
  exact Cuts.arm_scales (fun y => legalNode P V m v y) (fun y => legalNode P V m p y)
    (heights P V μ hμ weighted) hn r r' hr hr' (j.1,b) (l.1,b) hw hw' h hu hx s hs hen

def AgreeScales (v : Choice P V k) (j : (cat).Key v b) (w : Choice P V k) (l : (cat).Key w b) :=
  ∀ s, Cuts.beforeMeeting s →
    (Placement.enabled j.1 s ↔ Placement.enabled l.1 s) ∧
    (Placement.enabled j.1 s →
      Cuts.pathScales (siteAt v) (j.1,b) s = Cuts.pathScales (siteAt w) (l.1,b) s)

local notation "sameScales" => AgreeScales P V μ hμ weighted hn α b
local notation "onPair" => arm_scale_pair P V μ hμ weighted hn α b

variable (hk : m + Full.cap m ≤ k)

include hk

theorem scale_parent_note (u : NodeState P V k) (hl : u.2 ≠ none) :
    fromParent P V (cat) b (sameScales) u := by
  intro p hchild x y hx hy he v w hv sv hw sw s hs
  have ha := (arm_parent_note P V μ hμ weighted hn α b hk u hl
    p hchild x y hx hy he v w hv sv hw sw s hs).1
  refine ⟨ha,fun h => ?_⟩
  have h₁ := onPair v p x hv hx (by rwa [sv]) _ rfl s hs h
  have h₂ := onPair w p y hw hy (by rwa [sw]) _ he s hs (ha.mp h)
  exact h₁.trans h₂.symm

theorem scale_note (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Legal (TurnRead.base P V k)} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (tags).token u x = (tags).token u y) :
    sameScales v ((cat).pick x v b) w ((cat).pick y w b) := by
  refine inherit_edge P V (cat) b (sameScales)
    (fun _ _ _ _ => ⟨Iff.rfl,fun _ => rfl⟩) ?_ u
    (scale_parent_note P V μ hμ weighted hn α b hk u hl) hv sv hw sw he
  intro v j w l t c h₁ h₂ s hs
  obtain ⟨he,hf⟩ := h₁ s hs
  obtain ⟨he',hf'⟩ := h₂ s hs
  exact ⟨he.trans he',fun h => (hf h).trans (hf' (he.mp h))⟩

variable {x y : Legal (TurnRead.base P V k)} {p v : Choice P V k}
    (hp : 0 < x.val.count p) (hv : 0 < y.val.count v)
    (child : (kids p).Has (src v)) (hl : (src v).2 ≠ none)
    (he : (obs P V (Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)) b).token
      (src v) x =
      (obs P V (Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)) b).token (src v) y)
    (s : Fin 16 × Route m)
    (hen : Placement.enabled
      ((Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)).pick y v b).1 s)

include hp hv child hl he

include hen in
theorem arm_joined_scales (hs : Cuts.beforeMeeting s) :
    Cuts.pathScales (siteAt v) (((cat).pick y v b).1,b) s =
      Cuts.pathScales (siteAt p) (((cat).pick x p b).1,b) (Cuts.upSlot s) := by
  obtain ⟨t,ht,st⟩ := child_exists P V k x hp child
  obtain ⟨ha,h⟩ := scale_note P V μ hμ weighted hn α b hk
    (src v) hl ht st hv rfl he s hs
  exact (h (ha.mpr hen)).symm.trans (onPair t p x ht hp (by rwa [st]) _ rfl s hs (ha.mpr hen))

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets

namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "placeAt" => fun v : Choice P V k => placement P V v μ hμ weighted hn m
local notation "watchAt" => watch P V μ hμ weighted hn α
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α

variable (a d : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)

set_option quotPrecheck false
local notation "pa" => placeAt a.1
local notation "pd" => placeAt d.1
local notation "wa" => (a.2.2.1,a.2.1)
local notation "wd" => (d.2.2.1,d.2.1)
local notation "Da" => watchAt a.1 wa
local notation "Dd" => watchAt d.1 wd
local notation "za" => (show (Da).Transcript from a.2.2.2)
local notation "zd" => (show (Dd).Transcript from d.2.2.2)
set_option quotPrecheck true

def ArmScaleEdge : Prop :=
  ∀ s, Cuts.beforeMeeting s → Placement.enabled d.2.2.1 s →
    Cuts.pathScales pd wd s = Cuts.pathScales pa wa (Cuts.upSlot s)

namespace PacketWitness
variable
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {x y : Legal (TurnRead.base P V k)} {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
    (hu : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe y u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)

local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "site" => placement P V (Packet.tuple (pkg)) μ hμ weighted hn m

include ht in
theorem meeting_scales (s : Fin 16 × Route m) (hs : Cuts.atMeeting s)
    (hen : Placement.enabled (pkg).context.1 s) :
    Cuts.pathScales site (pkg).context s = Cuts.pathScales site (pkg).context (Cuts.otherSlot s) := by
  have hv := here_of_slot P V μ hμ weighted hn (pkg).tuple (pkg).context x
    ht.actual_monitor.1 ⟨s,hen⟩
  obtain ⟨r,hr,_⟩ := legal_selected P V m (pkg).tuple x hv
  exact Cuts.meeting_scales (fun y => legalNode P V m (pkg).tuple y) (heights P V μ hμ weighted)
    hn r hr (pkg).context ht.actual_monitor.1 s hs hen

include ht in
theorem switch_scales (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (pkg).context.1 (Cuts.switchUpSlot d a)) :
    Cuts.pathScales site (pkg).context (Cuts.switchUpSlot d a) =
      Cuts.pathScales site (pkg).context (Cuts.switchDownSlot d a) := by
  have hv := here_of_slot P V μ hμ weighted hn (pkg).tuple (pkg).context x
    ht.actual_monitor.1 ⟨_,hen⟩
  obtain ⟨r,hr,_⟩ := legal_selected P V m (pkg).tuple x hv
  exact Cuts.switch_scales (fun y => legalNode P V m (pkg).tuple y) (heights P V μ hμ weighted)
    hn r hr (pkg).context ht.actual_monitor.1 d a hen

include ht hu he

theorem join_scales (hl : (src (kidP).tuple).2 ≠ none) :
    ArmScaleEdge (topP).location (kidP).location := by
  let p := topP
  let c := kidP
  have h₁ : p.location = ⟨p.tuple,c.seed,(cat).pick x p.tuple c.seed⟩ := by
    unfold Packet.location
    rw [show p.key = (cat).pick x p.tuple p.seed from ht.key,
      show p.seed = c.seed from ht.join_seed hu b he]
  have h₂ : c.location = ⟨c.tuple,c.seed,(cat).pick y c.tuple c.seed⟩ := by
    unfold Packet.location
    rw [show c.key = (cat).pick y c.tuple c.seed from hu.key]
  rw [h₁,h₂]
  have hc := ht.join_child hu b he
  have hn' := ht.join_token hu b he

  intro s hs hen
  exact arm_joined_scales P V μ hμ weighted hn α c.seed hk
    ht.occurs hu.occurs hc hl hn' s hen hs

end PacketWitness
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
