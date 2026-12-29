/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTariff
public import IntervalSums.PacketPaymentsTree
public import IntervalSums.OccurrenceBalance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An exact identity for the population amounts

The transfer for the two physical intervals works for each tariff.
Adding over all occurrences cancels every incoming amount and
leaves the same total at starts and at stops.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem telescope_total {U : Type} (T : Flow.Tree U) (start stop recv : U → ℝ)
    (h : ∀ x ∈ T.subtrees,
      0 = stop x.top - start x.top + (x.childSum (fun y => recv y.top) - recv x.top))
    (hr : recv T.top = 0) : T.total start = T.total stop := by
  have hc := T.subtree_telescope stop (fun x => start x.top)
    (fun _ => 0) (fun x => recv x.top) h
  have hz : T.accumulate (fun _ => 0) = 0 := by
    clear h hr hc
    induction T <;> simp [Flow.Tree.accumulate, *]
  simp only [Flow.Tree.accumulate_top start,hz,hr,sub_zero] at hc
  exact (sub_eq_zero.mp hc.symm).symm

namespace VerifierTree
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

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x y : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    (F : Tariff Z)

include H

theorem tariff_side (hx : x ∈ T.subtrees) (b : Bool) :
    x.top.2.2.2.2.sideAmount weight F b =
      ((paymentChild x.branches b).map (fun y => y.top.2.2.2.2.receivedAmount weight F)).getD 0 := by
  obtain ⟨_,ht⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hx)
  cases hc : paymentChild x.branches b with
  | none => exact ht.amount_missing b F (by rw [H.branch_port hx b,hc]; rfl)
  | some y =>
    obtain ⟨_,hu⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees (payment_mem hx hc))
    exact ht.side_amount hu b (H.pay_edge hx hc) F

theorem tariff_children (hx : x ∈ T.subtrees) :
    x.top.2.2.2.2.sentAmount weight F =
      x.childSum (fun y => y.top.2.2.2.2.receivedAmount weight F) := by
  obtain ⟨_,ht⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hx)
  rw [ht.amount_sides F,H.tariff_side F hx false,H.tariff_side F hx true]
  cases x <;> simp [Flow.Tree.childSum,Flow.Tree.branches,paymentChild]

theorem exact_amount :
    T.total (fun t => t.2.2.2.2.entryAmount weight F) =
      T.total (fun t => t.2.2.2.2.exitAmount weight F) := by
  refine telescope_total T _ _ (fun t => t.2.2.2.2.receivedAmount weight F) ?_ ?_
  · intro x hx
    rw [← H.tariff_children F hx]
    exact x.top.2.2.2.2.amount_balance weight F
  · obtain ⟨_,ht⟩ := H.witness _ T.count_top_pos
    have hr : level P V T.top.1 = V.H + 1 := H.accepted.1.1.1
    rw [ht.tuple] at hr
    exact T.top.2.2.2.2.received_top weight F hr

end VerifierTree
end
end IntervalSums.TurnRead.Physical
