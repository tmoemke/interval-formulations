/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketArmCross
public import IntervalSums.PacketVerifierScaleFit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a source to the target of an oriented verification

The path can be followed starting at either endpoint. Here we start
on the source arm so that the resulting equality describes exactly
the source occurrence under consideration.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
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

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include H

open RankData.Cuts

omit H [Fintype Z] in
private theorem outgoing_indices {x y p q : ℕ} (d : Fin (Full.cap m)) (b : Bool)
    (i : ℕ) (hi : i < d.val) (hp : p = x/2) (hq : q = y/2)
    (hx : x%2 = armBit (armSlot d b b (i+1) hi))
    (hy : y%2 = armBit (armSlot d (!b) b (i+1) hi))
    (he : if i+1 = d.val then p = q else if !b then p+1 = q else q+1 = p) :
    if !b then x+1 = y else y+1 = x := by
  rw [armSlot_bit] at hx hy
  by_cases h : i+1 = d.val <;> cases b <;> simp [h] at hx hy he ⊢ <;> omega

set_option maxHeartbeats 600000 in
theorem outgoing_cross (ht : 0 < T.count t) (d : Fin (Full.cap m)) (b : Bool)
    (i : ℕ) (hi : i ≤ d.val) (he : Placement.enabled (pkg).context.1 (armSlot d b b i hi)) :
    ∃ v, 0 < T.count v ∧
      Placement.enabled v.2.2.2.2.context.1 (armSlot d (!b) b i hi) ∧
      v.2.2.2.2.height = (pkg).height ∧
      (if i = d.val then H.blockIndex t = H.blockIndex v
       else if !b then H.blockIndex t + 1 = H.blockIndex v
       else H.blockIndex v + 1 = H.blockIndex t) ∧
      (pkg).armReport d (armSlot d b b i hi) =
        v.2.2.2.2.armReport d (armSlot d (!b) b i hi) := by
  generalize heq : d.val - i = l
  induction l using Nat.strong_induction_on generalizing t i with
  | ind l ih =>
    rcases hi.lt_or_eq with h|h
    · obtain ⟨p,hp,hpe,hpt,hpx,hbt,hrt⟩ := H.arm_raise ht d b b i h he
      obtain ⟨q,hq,hqe,hqp,hpq,hrp⟩ := ih (d.val - (i+1)) (by omega) hp (i+1) h hpe rfl
      obtain ⟨v,hv,hve,hqv,hqx,hbv,hrv⟩ := H.arm_return hq d (!b) b i h hqe
      exact ⟨v,hv,hve,Nat.succ.inj (hqv.symm.trans (hqp.trans hpt)),
        by rw [if_neg h.ne]; exact outgoing_indices d b i h hpx hqx hbt hbv hpq,
        hrt.trans (hrp.trans hrv.symm)⟩
    obtain ⟨_,hw⟩ := H.witness t ht
    have hm : atMeeting (armSlot d b b i hi) := h
    have hf := hw.arm_meeting hm he
    rw [other_armSlot] at hf
    exact ⟨t,ht,hf.1,rfl,by rw [if_pos h],hf.2⟩


theorem outgoing (ht : 0 < T.count t) (d : Fin (Full.cap m)) (b : Bool)
    (he : Placement.enabled (pkg).context.1 (switchUpSlot d b)) :
    ∃ v, 0 < T.count v ∧ v.2.2.2.2.height = (pkg).height ∧
      (if !b then H.blockIndex t + 1 = H.blockIndex v else H.blockIndex v + 1 = H.blockIndex t) ∧
      Placement.enabled v.2.2.2.2.context.1 (Cuts.receiving d b) ∧
      pathScales (site) (pkg).context (switchDownSlot d b) =
        pathScales (placement P V hε hε' v.2.2.2.2.tuple μ hμ weighted hn m)
          v.2.2.2.2.context (Cuts.receiving d b) := by
  obtain ⟨v,hv,hve,hh,hi,hf⟩ := H.outgoing_cross ht d b 0 (Nat.zero_le _) he
  obtain ⟨_,hw⟩ := H.witness t ht
  have hd : 0 < d.val := hw.arm_distance rfl he
  rw [if_neg hd.ne] at hi
  exact ⟨v,hv,hh,hi,hve,congrArg (fun z => z.2.2.1) ((hw.arm_switch d b he).2.symm.trans hf)⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical
