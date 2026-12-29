/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketZeroExit
public import IntervalSums.PacketZeroEntry
public import IntervalSums.PacketProxyBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An additive objective for the entire proxy payoff

Pay the constant at the target, the zero-source term at its exact
stop, and only the remaining differences from the sampled lists.
The resolution-one case pays its adjustment at the target itself.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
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

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)


local notation "curveOf" => packetCurve P V hε hε' μ hμ weighted hn α raw (W := W)

variable (w : Z → ℝ)
    (T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W))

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

variable {T} {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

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
end IntervalSums.TurnRead.Physical
