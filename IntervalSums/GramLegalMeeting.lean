/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalArmJoin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Switching and meeting within a single saved key

For a positive distance recovered from the turn record, a descending
source is enabled exactly when the corresponding upward arm is enabled.
At the meeting, the ordinary split tests determine the presence of both
arms. Both changes of slot preserve the pair of physical scale exponents.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.Tally
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode}
    {hn : 0 < n} {v : Choice P V k} {w : Key n m M}
    (hv : LocalKey μ hμ mode hn v w)

local notation "D₀" => heights P V μ hμ mode
local notation "source" => legalNode P V m v
local notation "site" => legalPlacement P V μ hμ mode hn m v
local notation "lev" => level P V v

include hv

theorem LocalKey.switch_scales (d : Fin (Full.cap m)) (a : Bool)
    (he : Placement.enabled w.1 (Cuts.switchUpSlot d a)) :
    Cuts.pathScales site w (Cuts.switchUpSlot d a) =
      Cuts.pathScales site w (Cuts.switchDownSlot d a) := by
  obtain ⟨ω,hv,hw⟩ := hv
  obtain ⟨z,hz,_⟩ := legal_selected P V m v ω hv
  exact Cuts.switch_scales source D₀ hn z hz w hw d a he

theorem LocalKey.switch_iff (hk : Full.cap m ≤ k) (d : Fin (Full.cap m)) (a : Bool)
    (hd : d = sourceDistance P V m v lev (some a)) (hp : 0 < d.val) :
    Placement.enabled w.1 (Cuts.switchDownSlot d a) ↔
      Placement.enabled w.1 (Cuts.switchUpSlot d a) := by
  constructor
  · intro he
    obtain ⟨ω,hv,hw⟩ := hv
    obtain ⟨z,hz,hX⟩ := legal_selected P V m v ω hv
    have hr (c) : z.X.r c = TurnRead.rank ω.val c := by rw [hX]; rfl
    have hi : z.X.index lev (src v).1.lo = z.x := z.read _ le_rfl z.nonempty
    rw [distance z.X v hv hr hk,hi] at hd
    change d = PatternRoles.lookup V.H m lev (Turns.memory _ z.x) (!a) at hd
    have hc : Shift.Records V.H lev (Full.cap m) (z.x * 2^lev) (!a) d.val := by
      rw [hd] at hp ⊢
      exact lookup_positive_record hp
    obtain ⟨y,hy,hne,hd',_⟩ := Cuts.source_scales source D₀ hn z hz w hw d a he
      (z.X.block lev z.x) z.cuts.left.symm z.cuts.right.symm
    have h := Cuts.dest_of_direction hne hd'
    have hm := hc.neighbor_meet d.isLt (Nat.mul_div_cancel _ (Nat.two_pow_pos _)) h
    obtain ⟨arm,hs⟩ := Cuts.up_arm z.occ hy a d h hm
    rw [← hs]
    exact Cuts.enabled source D₀ hn z hz w hw _
  intro he
  rw [← width_enabled,width_path site,← hv.switch_scales d a he]
  simp only [Cuts.pathScales,ExpandedPositions.read,Option.isSome_map]
  exact he.2

theorem LocalKey.meeting_scales (d : Fin (Full.cap m)) (r b : Bool)
    (he : Placement.enabled w.1 (Cuts.armSlot d r b d.val le_rfl)) :
    Cuts.pathScales site w (Cuts.armSlot d r b d.val le_rfl) =
      Cuts.pathScales site w (Cuts.otherSlot (Cuts.armSlot d r b d.val le_rfl)) := by
  obtain ⟨ω,hv,hw⟩ := hv
  obtain ⟨z,hz,_⟩ := legal_selected P V m v ω hv
  exact Cuts.meeting_scales source D₀ hn z hz w hw _ rfl he

theorem LocalKey.meeting_iff (hD : 0 < Scale.digits ε) (u : ℕ) (d : Fin (Full.cap m))
    (r b : Bool) (hh : lev = u + d.val) (hp : 0 < d.val) :
    Placement.enabled w.1 (Cuts.armSlot d r b d.val le_rfl) ↔
      Ordinary.crosses (Decorated.base v) u := by
  obtain ⟨ω,hv,hw⟩ := hv
  obtain ⟨z,hz,hX⟩ := legal_selected P V m v ω hv
  have hr (c) : z.X.r c = TurnRead.rank ω.val c := by rw [hX]; rfl
  have hlev : (src v).1.level.val = u + (d.val - 1) + 1 := by
    rw [Nat.add_assoc,Nat.sub_add_cancel hp]
    exact hh
  have hi : z.X.index (src v).1.level.val (src v).1.lo = z.x := z.read _ le_rfl z.nonempty
  rw [cross_at hD ω.property hr hv.1 hv.2 hlev,hi]
  constructor
  · intro he
    obtain ⟨s,hs⟩ := Cuts.enabled_path source D₀ hn z hz w hw _ he
    cases s with
    | inr y =>
      have hf : some y.level = none :=
        congrArg (fun s : Fin 16 × Route m => Route.level s.2) hs
      contradiction
    | inl a =>
      have hk : a.k = d := congrArg (fun s => s.2.1) hs
      have ht : a.t = d.val :=
        congrArg (fun s : Fin 16 × Route m => Sum.elim Fin.val Fin.val s.2.2) hs
      have hu : a.h = u :=
        Nat.add_right_cancel ((congrArg (a.h + ·) ht.symm).trans (a.height.trans hh))
      rw [← hu]
      exact a.cross (ht.trans (Nat.sub_add_cancel hp).symm) (ht.trans (congrArg Fin.val hk.symm))
  intro hc
  obtain ⟨a,hk,ht,hr',hb⟩ := hc.arm ((congrArg (u + ·) (Nat.sub_add_cancel hp)).trans hh.symm)
    d (Nat.sub_add_cancel hp).symm r b
  have hs : Paths.slot Cuts.colors (.inl a) = Cuts.armSlot d r b d.val le_rfl := by
    change Cuts.armSlot a.k a.right a.sourceRight a.t a.within = _
    simp only [hk,ht,hr',hb]
  rw [← hs]
  exact Cuts.enabled source D₀ hn z hz w hw _

end
end IntervalSums.TurnRead.Physical.Build.Closed.Tally
