/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierPayoff
public import IntervalSums.GramGeoPacketVerifierPrediction
public import IntervalSums.GramPayoffScore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The payoff as a function of ranks, seed and argument selection
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "envAt" => CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

attribute [local instance] Policy.fin

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2

local notation "coords" => heights P V μ hμ weighted
local notation "owner" => src (Packet.tuple (topP))

include ht

theorem proxy_label {p : Pattern} {z : Z} (hz : (topP).startsAt weight p z) (a : Bool) :
    (topP).proxyLabel p a z =
      (coords).canonicalLabel H.ranks (topP).seed α levelAt (H.blockIndex t) p a
        ((coords).T levelAt ((coords).anchor ((P.addr z).index,a))) := by
  let x := (coords).T levelAt ((coords).anchor ((P.addr z).index,a))
  have hl : (topP).bandCount p ≤ m - ((topP).forecastDistance p a).val/2 :=
    upper (distances P V m (topP).tuple) levelAt (0,p,0) a
  refine Eq.trans ?_ ((coords).pairLabel_congr H.ranks (topP).seed α levelAt (H.blockIndex t)
    p a x hl _ (H.forecast_distance t ht hz.1 p a) (H.forecast_bands t ht hz.1 p))
  rcases Nat.eq_zero_or_pos ((topP).bandCount p) with h|h
  · have hs : (topP).proxyLabel p a z < 2^(topP).bandCount p / 2^0 :=
      (point (Grid.dyadic (Nat.zero_le _) hl) ((topP).predicted p a) x).isLt
    have hz' : (topP).proxyLabel p a z = 0 := by rw [h] at hs; norm_num at hs; omega
    rw [hz']
    exact (((coords).pairLabel_congr H.ranks (topP).seed α levelAt (H.blockIndex t)
      p a x hl (Nat.zero_le _) rfl h).trans ((coords).pairLabel_zero _ _ _ _ _ _ _ _ _ _)).symm
  rw [Packet.proxyLabel,H.predicted_true t ht hz h a]
  rfl

theorem proxy_payoff {z : Z} (hz : (topP).targets z) (hnz : weight z ≠ 0) :
    (topP).proxyPayoff H.ranks z =
      canonicalPayoff P V μ hμ weighted α H.ranks (topP).seed z ((topP).selection z) := by
  rw [canonicalPayoff]
  split
  · rename_i hp
    let p : Pattern := ⟨(topP).selection z,hp⟩
    have hs : (topP).startsAt weight p z :=
      ((topP).startsAt_iff weight z p).mpr ⟨hz.1,hnz,hz.2.1,rfl,hz.2.2⟩
    have hh : RankData.level P (Scale.levels P V) z = levelAt := hz.2.1
    dsimp only
    rw [(topP).proxyPayoff_eq H.ranks p z rfl,H.proxy_label t ht hs false,
      H.proxy_label t ht hs true,hh,H.target_index t ht hs,Packet.targetLabel,
      H.forecast_bands t ht hz.1 p]
  · rename_i hp
    exact (topP).proxyPayoff_none H.ranks z (not_not.mp hp)

include H in
theorem uniform_seed : (topP).seed = T.top.2.2.2.2.seed := by
  apply Eq.symm
  refine Flow.System.Valid.propagate H.accepted.2 (fun t => t.2.2.2.2.seed) ?_ ht
  intro u v hu hv b he
  obtain ⟨_,h₁⟩ := H.witness u hu
  obtain ⟨_,h₂⟩ := H.witness v hv
  exact h₁.join_seed h₂ b he

omit ht in
theorem sampled_canonical :
    sampledValue weight T =
      T.total fun v => ∑ z, if v.2.2.2.2.targets z then
        weight z * canonicalPayoff P V μ hμ weighted α H.ranks T.top.2.2.2.2.seed z
          (v.2.2.2.2.selection z) else 0 := by
  rw [sampledValue,dif_pos H.projected]
  change proxyValue weight T H.ranks = _
  rw [proxyValue,← Tree.accumulate_top]
  refine Tree.accumulate_eq_total T _ _ ?_
  intro x hx
  have hc := Tree.count_top_of_mem_subtrees hx
  refine Finset.sum_congr rfl fun z _ => ?_
  split
  · rename_i hz
    by_cases hw : weight z = 0
    · simp [hw]
    rw [H.proxy_payoff x.top hc hz hw,H.uniform_seed x.top hc]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
