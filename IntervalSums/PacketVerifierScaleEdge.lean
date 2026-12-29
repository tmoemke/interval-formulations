/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierScales
public import IntervalSums.PacketVerifierTerminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Both scale exponents over the verification arms -/
namespace IntervalSums
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u u' P L e e' : ℕ} {C C' : Cuts} {Ω Ω' I B Y Y' : Type}


namespace RankData.Cuts

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m u' C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
include hr hw

include hr' hw' in
theorem arms_same_scales {a : r.X.Arm m u r.x} {a' : r'.X.Arm m u' r'.x} (h : a.Same a') :
    pathScales (placement node d hn) w (Paths.slot colors (.inl a)) =
      pathScales (placement node' d hn) w' (Paths.slot colors (.inl a')) := by
  obtain ⟨hl,hh⟩ := h.blocks r.cuts r'.cuts
  rw [pathScales_eq node d hn r hr w hw (.inl a),
    pathScales_eq node' d hn r' hr' w' hw' (.inl a'),hl,hh,
    show levelAt u (Route.source (Paths.slot colors (.inl a)).2) = _ from h.level]
  rfl

include hr' hw' in
theorem arm_scales (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (s : Fin 16 × Route m) (hs : beforeMeeting s) (he : Placement.enabled w.1 s) :
    pathScales (placement node d hn) w s =
      pathScales (placement node' d hn) w' (upSlot s) := by
  obtain ⟨z,rfl⟩ := enabled_path node d hn r hr w hw s he
  cases z with
  | inr _ => exact False.elim hs
  | inl a =>
    rw [arm_up_slot a hX hu hx hs]
    exact arms_same_scales node node' d hn r r' hr hr' w w' hw hw' (a.same_up hX hu hx hs)

theorem meeting_scales (s : Fin 16 × Route m) (hs : atMeeting s)
    (he : Placement.enabled w.1 s) :
    pathScales (placement node d hn) w s = pathScales (placement node d hn) w (otherSlot s) := by
  obtain ⟨z,rfl⟩ := enabled_path node d hn r hr w hw s he
  cases z with
  | inr _ => exact False.elim hs
  | inl a =>
    rw [arm_other_slot a hs]
    exact arms_same_scales node node d hn r r hr hr w w hw hw (a.same_other hs)

theorem switch_scales (k : Fin (Full.cap m)) (side : Bool)
    (he : Placement.enabled w.1 (switchUpSlot k side)) :
    pathScales (placement node d hn) w (switchUpSlot k side) =
      pathScales (placement node d hn) w (switchDownSlot k side) := by
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw _ he
  cases z with
  | inr v =>
    have he : some v.level = none := congrArg (fun s : Fin 16 × Route m => Route.level s.2) hz
    contradiction
  | inl a =>
    have hk : a.k = k := congrArg (fun s => s.2.1) hz
    have hrb : (a.right,a.sourceRight) = (side,side) :=
      Arm.colors.injective (colors.injective (congrArg Prod.fst hz))
    have ht : a.t = 0 := congrArg (fun s : Fin 16 × Route m => Sum.elim Fin.val Fin.val s.2.2) hz
    have hb : a.sourceRight = side := congrArg Prod.snd hrb
    have hs : a.right = a.sourceRight := (congrArg Prod.fst hrb).trans hb.symm
    subst k side
    obtain ⟨hl,hh⟩ := switch_blocks a ht hs r.cuts
    have hu : a.h = u := by simpa [ht] using a.height
    rw [← switchUpSlot_eq a ht hs,← switchDownSlot_eq a ht hs,
      pathScales_eq node d hn r hr w hw (.inl a),
      pathScales_eq node d hn r hr w hw (.inr (switchDown a ht hs)),hl,hh]
    have h₀ : levelAt u (Route.source (Paths.slot colors (.inl a)).2) = u :=
      (arm_level a).trans hu
    rw [h₀]
    rfl

end RankData.Cuts
end
end IntervalSums

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (α : I → ℝ)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (b : PhysicalSeeds m M)

local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)
local notation "trees" => pick P V k hε hε'
local notation "monitorAt" => watch P V hε hε' μ hμ weighted hn α
local notation "siteAt" => (fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m)
local notation "positive" => at_pick P V hε hε' μ hμ weighted hn α raw b
local notation "tags" => obs P V hε hε' (cat) b


theorem arm_scale_pair (v p : Choice P V k) (x : Samples P V)
    (hv : 0 < (trees x).count v) (hp : 0 < (trees x).count p) (child : (kids p).Has (src v))
    (l : (cat).Key p b) (hh : l = (cat).pick x p b)
    (s : Fin 16 × Route m) (hs : Cuts.beforeMeeting s)
    (hen : Placement.enabled ((cat).pick x v b).1 s) :
    Cuts.pathScales (siteAt v) (((cat).pick x v b).1,b) s =
      Cuts.pathScales (siteAt p) (l.1,b) (Cuts.upSlot s) := by
  let j := (cat).pick x v b
  have ha := positive x p hp
  rw [← hh] at ha
  obtain ⟨⟨_,hw⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α v (j.1,b) raw j.2 x).mp
    (positive x v hv)
  obtain ⟨⟨_,hw'⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α p (l.1,b) raw l.2 x).mp ha
  have hc := here_of_slot P V hε hε' μ hμ weighted hn v (j.1,b) x hw ⟨s,hen⟩
  have ht := (TurnRead.exact P V k hε hε' x.1.property x.2).choose_spec
  obtain ⟨hl',hu,hl,hhi⟩ := (Schedule.occupied (carries k) ht.1.2 hp child).1 hc.2
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' v x m hc
  obtain ⟨r',hr',hX'⟩ := selected P V hε hε' p x m ⟨hp,hl'⟩
  have h := hX'.trans hX.symm
  have hx := r.parent r' h hu hl (Nat.succ_le_succ hhi)
  exact Cuts.arm_scales (fun y => node P V hε hε' v y m) (fun y => node P V hε hε' p y m)
    (heights P V μ hμ weighted) hn r r' hr hr' (j.1,b) (l.1,b) hw hw' h hu hx s hs hen

def AgreeScales (v : Choice P V k) (j : (cat).Key v b) (w : Choice P V k) (l : (cat).Key w b) :=
  ∀ s, Cuts.beforeMeeting s →
    (Placement.enabled j.1 s ↔ Placement.enabled l.1 s) ∧
    (Placement.enabled j.1 s →
      Cuts.pathScales (siteAt v) (j.1,b) s = Cuts.pathScales (siteAt w) (l.1,b) s)

local notation "sameScales" => AgreeScales P V hε hε' μ hμ weighted hn α raw b
local notation "onPair" => arm_scale_pair P V hε hε' μ hμ weighted hn α raw b

variable (hk : m + Full.cap m ≤ k)

include hk

theorem scale_parent_note (u : NodeState P V k) (hl : u.2 ≠ none) :
    fromParent P V hε hε' (cat) b (sameScales) u := by
  intro p hchild x y hx hy he v w hv sv hw sw s hs
  have ha := (arm_parent_note P V hε hε' μ hμ weighted hn α raw b hk u hl
    p hchild x y hx hy he v w hv sv hw sw s hs).1
  refine ⟨ha,fun h => ?_⟩
  have h₁ := onPair v p x hv hx (by rwa [sv]) _ rfl s hs h
  have h₂ := onPair w p y hw hy (by rwa [sw]) _ he s hs (ha.mp h)
  exact h₁.trans h₂.symm

theorem scale_note (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Samples P V} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (tags).token u x = (tags).token u y) :
    sameScales v ((cat).pick x v b) w ((cat).pick y w b) := by
  refine inherit_edge P V hε hε' (cat) b (sameScales)
    (fun _ _ _ _ => ⟨Iff.rfl,fun _ => rfl⟩) ?_ u
    (scale_parent_note P V hε hε' μ hμ weighted hn α raw b hk u hl) hv sv hw sw he
  intro v j w l t c h₁ h₂ s hs
  obtain ⟨he,hf⟩ := h₁ s hs
  obtain ⟨he',hf'⟩ := h₂ s hs
  exact ⟨he.trans he',fun h => (hf h).trans (hf' (he.mp h))⟩

variable {x y : Samples P V} {p v : Choice P V k}
    (hp : 0 < (pick P V k hε hε' x).count p) (hv : 0 < (pick P V k hε hε' y).count v)
    (child : (kids p).Has (src v)) (hl : (src v).2 ≠ none)
    (he : (obs P V hε hε' (Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)) b).token
      (src v) x =
      (obs P V hε hε' (Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)) b).token (src v) y)
    (s : Fin 16 × Route m)
    (hen : Placement.enabled
      ((Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)).pick y v b).1 s)

include hp hv child hl he


include hen in
theorem arm_joined_scales (hs : Cuts.beforeMeeting s) :
    Cuts.pathScales (siteAt v) (((cat).pick y v b).1,b) s =
      Cuts.pathScales (siteAt p) (((cat).pick x p b).1,b) (Cuts.upSlot s) := by
  obtain ⟨t,ht,st⟩ := child_exists P V k hε hε' x hp child
  obtain ⟨ha,h⟩ := scale_note P V hε hε' μ hμ weighted hn α raw b hk
    (src v) hl ht st hv rfl he s hs
  exact (h (ha.mpr hen)).symm.trans (onPair t p x ht hp (by rwa [st]) _ rfl s hs (ha.mpr hen))

end
end IntervalSums.TurnRead.Physical

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "placeAt" => fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m
local notation "watchAt" => watch P V hε hε' μ hμ weighted hn α
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw

variable (a d : PacketKey P V hε hε' μ hμ weighted hn α raw)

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
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x y : Samples P V} {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
    (hu : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe y u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)

local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)
local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))


local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include ht in
theorem meeting_scales (s : Fin 16 × Route m) (hs : Cuts.atMeeting s)
    (hen : Placement.enabled (pkg).context.1 s) :
    Cuts.pathScales site (pkg).context s = Cuts.pathScales site (pkg).context (Cuts.otherSlot s) := by
  have hv := here_of_slot P V hε hε' μ hμ weighted hn (pkg).tuple (pkg).context x
    ht.actual_monitor.1 ⟨s,hen⟩
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (pkg).tuple x m hv
  exact Cuts.meeting_scales (fun y => node P V hε hε' (pkg).tuple y m) (heights P V μ hμ weighted)
    hn r hr (pkg).context ht.actual_monitor.1 s hs hen

include ht in
theorem switch_scales (d : Fin (Full.cap m)) (a : Bool)
    (hen : Placement.enabled (pkg).context.1 (Cuts.switchUpSlot d a)) :
    Cuts.pathScales site (pkg).context (Cuts.switchUpSlot d a) =
      Cuts.pathScales site (pkg).context (Cuts.switchDownSlot d a) := by
  have hv := here_of_slot P V hε hε' μ hμ weighted hn (pkg).tuple (pkg).context x
    ht.actual_monitor.1 ⟨_,hen⟩
  obtain ⟨r,hr,_⟩ := selected P V hε hε' (pkg).tuple x m hv
  exact Cuts.switch_scales (fun y => node P V hε hε' (pkg).tuple y m) (heights P V μ hμ weighted)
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
  exact arm_joined_scales P V hε hε' μ hμ weighted hn α raw c.seed hk
    ht.occurs hu.occurs hc hl hn' s hen hs

end PacketWitness
end
end IntervalSums.TurnRead.Physical
