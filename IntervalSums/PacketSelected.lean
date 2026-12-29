/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPaymentsTree
public import IntervalSums.PacketCopyGeometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The value of the slots chosen for copying

With positive total weight the selector chooses an existing child.
That child's payment on the selected slot is the score of the saved
record in the parent. At zero weight both contributions vanish.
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

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)
    (r : x.top.2.2.2.2.Roles)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "addr" => (pkt).location
local notation "f" => paymentScore weight curveOf x r
local notation "slotsAt" => payChildren weight curveOf addr (x.top.2.2.1,x.top.2.2.2.1) r x.branches
local notation "topOn" => (src (pkt).tuple).2 ≠ none
local notation "goOn" => 0 < level P V (pkt).tuple ∧ (pkt).More r
set_option quotPrecheck true

include H hx

set_option maxHeartbeats 600000 in
theorem selected_slot (hs : topOn) (hg : goOn) (hp : (pkt).total weight r.val ≠ 0)
    (i : Lengths.Chosen ((pkt).resolution r) r.val.1.val r.val.2.2.val) :
    slotsAt (((pkt).draw r).sel i) = f (((pkt).records r).source (.inl i)) := by
  obtain ⟨_,ht⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hx)
  let a := ((pkt).draw r).sel i
  cases hc : paymentChild x.branches a.1 with
  | none =>
    have hm : x.top.port (Wire.side a.1) = none := by rw [H.branch_port hx a.1,hc]; rfl
    exact ((ht.selector_positive r hp i).ne' (ht.missing_weight a.1 hg.1 r hm)).elim
  | some y =>
    have hy := payment_mem hx hc
    obtain ⟨_,hu⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hy)
    have he := H.pay_edge hx hc
    exact (ht.pay_read hu a.1 he hg.1 r hg.2 curveOf hc a.2).trans
      (ht.copied_score hu a.1 he hg.1 r hg.2 hs hp i rfl H.projected hx rfl hy rfl)

theorem selected_payment (hs : topOn) (hg : goOn) :
    (pkt).selectedPay weight r slotsAt = (pkt).keptPay weight r f := by
  unfold Packet.selectedPay Packet.keptPay
  by_cases hp : (pkt).total weight r.val = 0
  · rw [hp,zero_mul,zero_mul]
  exact congrArg ((pkt).total weight r.val * ·)
    (congrArg (Law.uniform _).avg (funext (H.selected_slot hx r hs hg hp)))

end VerifierTree
end
end IntervalSums.TurnRead.Physical
