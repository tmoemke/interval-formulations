/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawSelected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Pointwise comparison for the selected address

The two score arguments share a resolution and hence one coarsening
charge. An omitted argument is independent of its assigned label.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical PatternRoles Finset
noncomputable section

variable {n H : ℕ} {S A I Z : Type}
  (P : Instance n A S I Z) (L : Levels I H) (p : Pattern) (q : ℕ) (z : Z) (v : ℕ)

theorem payoff_charge (x y : Bool → ℕ) (c : ℝ) (f : Bool → ℝ)
    (hc : 0 ≤ c) (hf : ∀ b, 0 ≤ f b)
    (hb : ∀ b, p.val b ≠ none →
      |argument L p q (P.addr z).index b v (x b) -
        argument L p q (P.addr z).index b v (y b)| ≤ c + f b) :
    |payoff P L p q z v (x false) (x true) - payoff P L p q z v (y false) (y true)| ≤
      c + ∑ b, f b := by
  have h (b : Bool) :
      |argument L p q (P.addr z).index b v (x b) -
        argument L p q (P.addr z).index b v (y b)| ≤ c + ∑ a, f a := by
    refine le_trans ?_ (add_le_add le_rfl (single_le_sum (f := f) (fun d _ => hf d) (mem_univ b)))
    by_cases he : p.val b = none
    · simp [argument,he]
      exact add_nonneg hc (hf b)
    exact hb b he
  exact ((P.addr z).score.lip (argument_mem _ _ _ _ _ _ _) (argument_mem _ _ _ _ _ _ _)
    (argument_mem _ _ _ _ _ _ _) (argument_mem _ _ _ _ _ _ _)).trans (max_le (h false) (h true))

end
end IntervalSums.Upper.NamedKey.GridFit.Target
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
    {weighted : Bool} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W


attribute [local instance] Policy.fin

local notation "coords" => heights P V μ hμ weighted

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



local notation "owner" => src (Packet.tuple (topP))

include ht

local notation "scoreRaw" => rawPayoff P V μ hμ weighted m M (VerifierTree.ranks H)

set_option maxHeartbeats 600000 in
theorem proxy_raw {z : Z} (hz : (topP).targets z) (hnz : weight z ≠ 0) :
    |(topP).proxyPayoff H.ranks z - scoreRaw z ((topP).selection z)| ≤
      (topP).coarseCharge z + ∑ b, (topP).rawCharge H.ranks z b := by
  by_cases ha : (topP).selection z = fun _ => none
  · rw [(topP).proxyPayoff_none H.ranks z ha,rawPayoff,dif_neg (not_not.mpr ha),sub_self,abs_zero]
    exact add_nonneg ((topP).coarseCharge_nonneg _) (Finset.sum_nonneg fun b _ =>
      (topP).rawCharge_nonneg _ _ b)
  let p : Pattern := ⟨(topP).selection z,ha⟩
  rw [(topP).proxyPayoff_eq H.ranks p z rfl,H.raw_eq t ht hz p rfl]
  refine Target.payoff_charge _ _ p _ _ _
    (fun b => (topP).proxyLabel p b z) ((topP).rawAt H.ranks p z)
    _ ((topP).rawCharge H.ranks z) ((topP).coarseCharge_nonneg _)
      ((topP).rawCharge_nonneg _ _) ?_
  intro b hb
  rw [H.selected_proxy t ht hz hnz p rfl b hb,(topP).rawCharge_active H.ranks p z b rfl hb,
    (topP).coarseCharge_active p z rfl]
  exact ((topP).rawPair H.ranks z b).prediction_raw coords levelAt ((topP).forecastDistance p b)
    (Packet.forecastDir p b) α (endpointCut P z b).val (Scale.levels P V) p
    (P.addr z).index b _ _ ((topP).rawUpper p b)

set_option maxHeartbeats 600000 in
theorem raw_exact {z : Z} (hz : (topP).targets z) :
    |scoreRaw z ((topP).selection z) - (topP).exactPayoff H.ranks z| ≤
      (topP).coarseCharge z + ∑ b, (topP).ambiguityCharge H.ranks z b := by
  by_cases ha : (topP).selection z = fun _ => none
  · rw [(topP).exactPayoff_none H.ranks z ha,rawPayoff,dif_neg (not_not.mpr ha),sub_self,abs_zero]
    exact add_nonneg ((topP).coarseCharge_nonneg _) (Finset.sum_nonneg fun b _ =>
      (topP).ambiguityCharge_nonneg _ _ b)
  let p : Pattern := ⟨(topP).selection z,ha⟩
  rw [(topP).exactPayoff_eq H.ranks p z rfl,H.raw_eq t ht hz p rfl]
  refine Target.payoff_charge _ _ p _ _ _
    ((topP).rawAt H.ranks p z) (fun b => (topP).exactLabel H.ranks p b z)
    _ ((topP).ambiguityCharge H.ranks z) ((topP).coarseCharge_nonneg _)
      ((topP).ambiguityCharge_nonneg _ _) ?_
  intro b hb
  rw [(topP).ambiguityCharge_active H.ranks p z b rfl hb,(topP).coarseCharge_active p z rfl]
  exact ((topP).rawPair H.ranks z b).raw_exact coords levelAt ((topP).forecastDistance p b)
    (Scale.levels P V) p (P.addr z).index b _ _ ((topP).rawUpper p b)
    H.ranks (endpointCut P z b) rfl

set_option maxHeartbeats 600000 in
theorem proxy_exact {z : Z} (hz : (topP).targets z) (hnz : weight z ≠ 0) :
    |(topP).proxyPayoff H.ranks z - (topP).exactPayoff H.ranks z| ≤
      (topP).coarseCharge z + ∑ b, ((topP).rawCharge H.ranks z b +
        (topP).ambiguityCharge H.ranks z b) := by
  have hf (b) := add_nonneg ((topP).rawCharge_nonneg H.ranks z b)
    ((topP).ambiguityCharge_nonneg H.ranks z b)
  by_cases ha : (topP).selection z = fun _ => none
  · rw [(topP).proxyPayoff_none H.ranks z ha,(topP).exactPayoff_none H.ranks z ha,sub_self,abs_zero]
    exact add_nonneg ((topP).coarseCharge_nonneg _) (Finset.sum_nonneg fun b _ => hf b)
  let p : Pattern := ⟨(topP).selection z,ha⟩
  rw [(topP).exactPayoff_eq H.ranks p z rfl,(topP).proxyPayoff_eq H.ranks p z rfl]
  refine Target.payoff_charge _ _ p _ _ _
    (fun b => (topP).proxyLabel p b z) (fun b => (topP).exactLabel H.ranks p b z)
    _ (fun b => (topP).rawCharge H.ranks z b + (topP).ambiguityCharge H.ranks z b)
    ((topP).coarseCharge_nonneg _) hf ?_
  intro b hb
  rw [H.selected_proxy t ht hz hnz p rfl b hb,(topP).rawCharge_active H.ranks p z b rfl hb,
    (topP).ambiguityCharge_active H.ranks p z b rfl hb,(topP).coarseCharge_active p z rfl]
  exact ((topP).rawPair H.ranks z b).prediction_exact coords levelAt ((topP).forecastDistance p b)
    (Packet.forecastDir p b) α (Scale.levels P V) p (P.addr z).index b _ _
    ((topP).rawUpper p b) H.ranks (endpointCut P z b) rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
