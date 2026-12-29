/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactEnabled
public import IntervalSums.PacketPolicyGate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Descending slots for an actual neighboring pair

The distance gate turns an occupied adjacent pair into a pair with a
specified meeting distance, both locally and on the sampled rank vector.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

def dest (x : ℕ) (dir : Option Bool) :=
  match dir with
  | none => x
  | some a => if a then x-1 else x+1

def present {n L : ℕ} (R : RankData n L) (h x : ℕ) (dir : Option Bool) : Prop :=
  match dir with
  | none => True
  | some a => ∃ j ∈ R.occupied h, if !a then x+1 = j else j+1 = x

theorem dest_eq {x y : ℕ} {a : Bool}
    (h : if !a then x+1 = y else y+1 = x) : dest x (some a) = y := by
  cases a <;> simp [dest] at h ⊢ <;> omega

theorem dest_of_direction {x y : ℕ} {a : Bool} (hne : y = x ∨ y+1 = x ∨ x+1 = y)
    (hd : direction x y = some a) : if !a then x+1 = y else y+1 = x := by
  unfold direction at hd
  split at hd
  · contradiction
  cases a <;> simp at hd ⊢ <;> omega

theorem up_arm {n L m h x y : ℕ} {R : RankData n L}
    (hx : x ∈ R.occupied h) (hy : y ∈ R.occupied h) (a : Bool) (d : Fin (Full.cap m))
    (hne : if !a then x+1 = y else y+1 = x)
    (hm : x/2^d.val = y/2^d.val ∧ ∀ t, t < d.val → x/2^t ≠ y/2^t) :
    ∃ z : R.Arm m h x, Paths.slot colors (.inl z) = switchUpSlot d a := by
  cases a
  · change x+1 = y at hne
    subst y
    exact ⟨⟨h,x,d,0,false,false,hx,hy,rfl,Nat.zero_le _,hm.2,hm.1,by simp⟩,rfl⟩
  change y+1 = x at hne
  subst x
  exact ⟨⟨h,y,d,0,true,true,hy,hx,rfl,Nat.zero_le _,fun t ht => (hm.2 t ht).symm,
    hm.1.symm,by simp⟩,rfl⟩

end
end IntervalSums.RankData.Cuts

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W


attribute [local instance] Policy.fin

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2



local notation "coords" => heights P V μ hμ weighted
local notation "owner" => src (Packet.tuple (topP))

include H ht


local notation "placeAt" => fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m
local notation "site" => placement P V hε hε' (Packet.tuple (topP)) μ hμ weighted hn m

theorem up_present (hl : (owner).2 ≠ none) (a : Bool)
    (hp : 0 < (sourceDistance P V m (topP).tuple levelAt (some a)).val)
    (h : Cuts.present H.ranks levelAt (H.blockIndex t) (some a)) :
    Placement.enabled (topP).context.1
      (Cuts.switchUpSlot (sourceDistance P V m (topP).tuple levelAt (some a)) a) := by
  obtain ⟨y,hy,hne⟩ := h
  simp only [sourceDistance,H.forecast_lookup t ht hl] at hp ⊢
  let d := PatternRoles.lookup V.H m levelAt (Turns.memory _ (H.blockIndex t)) (!a)
  have hm := (lookup_positive_record hp).neighbor_meet d.isLt
    (Nat.mul_div_cancel _ (Nat.two_pow_pos _)) hne
  have hx : H.blockIndex t ∈ H.ranks.occupied levelAt := H.ranks.index_mem _ _
  obtain ⟨z,hz⟩ := Cuts.up_arm hx hy a d hne hm
  rw [← hz]
  exact H.arm_present ht hl z

set_option maxHeartbeats 600000 in
theorem up_from_down (hl : (owner).2 ≠ none) (a : Bool)
    (hp : 0 < (sourceDistance P V m (topP).tuple levelAt (some a)).val)
    (hen : Placement.enabled (topP).context.1
      (Cuts.switchDownSlot (sourceDistance P V m (topP).tuple levelAt (some a)) a)) :
    Placement.enabled (topP).context.1
      (Cuts.switchUpSlot (sourceDistance P V m (topP).tuple levelAt (some a)) a) := by
  let d := sourceDistance P V m (topP).tuple levelAt (some a)
  obtain ⟨x,hw⟩ := H.witness t ht
  have hv : here P V hε hε' (topP).tuple x := ⟨hw.occurs,hl⟩
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' (topP).tuple x m hv
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hl
  let f := fun y => node P V hε hε' (topP).tuple y m
  obtain ⟨y,hy,hne,hd,_⟩ := Cuts.source_scales f coords hn
    r hr (topP).context hw.actual_monitor.1 d a hen (H.block t) h₁ h₂
  have he := Cuts.dest_of_direction hne hd
  have hm := distance_meet P V hε hε' (topP).tuple x hv r hX hk (!a) hp y he
  obtain ⟨z,hz⟩ := Cuts.up_arm r.occ hy a d he hm
  rw [← hz]
  exact Cuts.enabled f coords hn r hr (topP).context hw.actual_monitor.1 _

end VerifierTree
end
end IntervalSums.TurnRead.Physical
