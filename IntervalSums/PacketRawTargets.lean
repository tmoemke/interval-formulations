/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The comparison estimates at the unique target

The same shift charge that pays for the exact label at the target
also pays for the rounding of the selected source labels.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

namespace VerifierTree

variable (H : VerifierTree weight hk probe T)

include H

local notation "scoreRaw" => rawPayoff P V μ hμ weighted m M (VerifierTree.ranks H)

theorem coarse_bound (z : Z) : (H.targetPacket z).coarseCharge z ≤ H.charge z / 18 := by
  unfold Packet.coarseCharge
  split
  · rename_i hp
    have hc := H.resolution_charge z ⟨_,hp⟩
    rw [Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv] at hc
    rw [div_eq_mul_inv]
    linarith only [hc]
  exact div_nonneg (H.charge_nonneg _) (by norm_num)

theorem target_proxy_raw (z : Z) (hnz : weight z ≠ 0) :
    |(H.targetPacket z).proxyPayoff H.ranks z - scoreRaw z ((H.targetPacket z).selection z)| ≤
      H.charge z / 18 + ∑ b, (H.targetPacket z).rawCharge H.ranks z b :=
  (H.proxy_raw (H.targetTuple z) (node_count (T := T) (H.targetNode z)) (H.target_spec z) hnz).trans
    (add_le_add (H.coarse_bound z) le_rfl)

theorem target_raw_exact (z : Z) :
    |scoreRaw z ((H.targetPacket z).selection z) - (H.targetPacket z).exactPayoff H.ranks z| ≤
      H.charge z / 18 + ∑ b, (H.targetPacket z).ambiguityCharge H.ranks z b :=
  (H.raw_exact (H.targetTuple z) (node_count (T := T) (H.targetNode z)) (H.target_spec z)).trans
    (add_le_add (H.coarse_bound z) le_rfl)

theorem target_proxy_exact (z : Z) (hnz : weight z ≠ 0) :
    |(H.targetPacket z).proxyPayoff H.ranks z - (H.targetPacket z).exactPayoff H.ranks z| ≤
      H.charge z / 18 + ∑ b, ((H.targetPacket z).rawCharge H.ranks z b +
        (H.targetPacket z).ambiguityCharge H.ranks z b) :=
  (H.proxy_exact (H.targetTuple z) (node_count (T := T) (H.targetNode z)) (H.target_spec z) hnz).trans
    (add_le_add (H.coarse_bound z) le_rfl)

end VerifierTree
end
end IntervalSums.TurnRead.Physical
