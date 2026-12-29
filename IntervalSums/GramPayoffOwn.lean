/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPayoffErrors
public import IntervalSums.GramPayoffCancellation
public import IntervalSums.GramPayoffTransfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a role at its own packet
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

local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

local notation "startAt" => packetStart (k := k) (m := m) (M := M) P V μ hμ weighted hn α (W := W)
local notation "selectAt" => packetSelector (k := k) (m := m) (M := M) P V μ hμ weighted hn α (D := W)
local notation "look" => fun t : fullTuple => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))

namespace Packet
variable (a : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W) (w : Z → ℝ) (r : a.Roles)

abbrev Chosen := Lengths.Chosen (a.resolution r) r.val.1.val r.val.2.2.val

def keptPay (f : a.Mark r → ℝ) :=
  a.total w r.val * (Law.uniform (a.Chosen r)).avg (fun i => f ((a.records r).source (.inl i)))

def selectedPay (g : a.Places r → ℝ) :=
  a.total w r.val * (Law.uniform (a.Chosen r)).avg (fun i => g ((a.draw r).sel i))

def population (f : a.Mark r → ℝ) :=
  a.total w r.val * (initialAddress (k := k) (m := m) (M := M) P V μ hμ weighted hn w α a.location r).avg f

end Packet

namespace PacketTuple
variable (t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (r : t.2.2.2.2.Roles)

local notation "a" => look t

omit [Fintype Z] in
theorem own_list :
    startAt (a).location r t = ((a).records r).source ∘ ((a).order r).symm :=
  readStart_save (k := k) (m := m) (M := M) P V μ hμ weighted hn α (a).tuple (a).context
    (a).transcript r (a).draw (a).records (a).extra

omit [Fintype Z] in
theorem own_selector : selectAt (a).location r t = ((a).draw r).sel :=
  readSelector_save (k := k) (m := m) (M := M) P V μ hμ weighted hn α (a).tuple (a).context
    (a).transcript r (a).draw (a).records (a).extra

theorem own_mean (w : Z → ℝ) (f : (a).Mark r → ℝ) :
    (a).total w r.val * (Law.uniform (Fin (slots ((a).resolution r) r.val.1.val r.val.2.2.val))).avg
      (fun i => f (startAt (a).location r t i)) = (a).sourcePay w r f := by
  rw [own_list,Packet.sourcePay,Law.uniform_avg,Law.uniform_avg,
    Fintype.card_congr ((a).order r).symm]
  congr 2
  exact Fintype.sum_equiv ((a).order r).symm _ _ fun _ => rfl

end PacketTuple
end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
