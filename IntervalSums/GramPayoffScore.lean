/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffZeroExit
public import IntervalSums.GramPayoffZeroEntry
public import IntervalSums.GramPayoffProxyBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An additive objective for the entire proxy payoff
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "G₀" => TurnRead.base P V k

variable (w : Z → ℝ)
    (T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W))

def Packet.initialBase (a : saved) (w : Z → ℝ) :=
  ∑ z, if a.targets z then w z * (P.addr z).score.eval 1 1 else 0

def fixedScore (t : fullTuple) :=
  t.2.2.2.2.initialBase w + unitBase w t.2.2.2.2 + t.2.2.2.2.localBase w

def packetScore (t : fullTuple) := fixedScore w t + exitScore w t

def proxyValue (R : RankData n V.H) :=
  T.total fun t => ∑ z, if t.2.2.2.2.targets z then w z * t.2.2.2.2.proxyPayoff R z else 0

def sampledValue :=
  if h : (G₀).Accepted (T.map Prod.fst) then
    proxyValue w T (Scale.decoded (Decorated.decode h).choose_spec.2.1)
  else 0

theorem Packet.full_proxy (a : saved) (R : RankData n V.H) :
    a.initialBase w + unitBase w a + a.entryAmount w (baseTariff P V w R) +
        (∑ z, if a.targets z then w z * a.proxyCorrection R z else 0) =
      ∑ z, if a.targets z then w z * a.proxyPayoff R z else 0 := by
  rw [add_assoc (a.initialBase w),add_assoc (a.initialBase w),a.entry_proxyPayoff w R,
    initialBase,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split <;> ring

variable {T} {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)

theorem base_total :
    T.total (fun t => t.2.2.2.2.localBase weight) =
      T.total (fun t => t.2.2.2.2.entryAmount weight (baseTariff P V weight H.ranks)) := by
  rw [H.exact_amount,← Tree.accumulate_top (fun t : fullTuple => t.2.2.2.2.localBase weight)]
  exact Tree.accumulate_eq_total T _ _ (fun _ hx => H.localBase_eq hx)

include H
theorem value_eq :
    T.total (fixedScore weight) + sampledDifference weight T = sampledValue weight T := by
  rw [sampledValue,sampledDifference,dif_pos H.projected,dif_pos H.projected]
  change T.total (fixedScore weight) + proxyDifference weight T H.ranks =
    proxyValue weight T H.ranks
  unfold fixedScore proxyDifference proxyValue
  rw [Tree.total_add,H.base_total,← Tree.total_add,← Tree.total_add]
  exact congrArg (fun f => T.total f) (funext fun t => t.2.2.2.2.full_proxy weight H.ranks)

end VerifierTree

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
