/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketChargePick
public import IntervalSums.PacketChargeSplit
public import IntervalSums.PacketPairBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Grouping the total pair loss by query incidence

The sum over occurrences includes all multiplicities. At one incidence
the resulting nonnegative sum dominates the term at any one occurrence.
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
    {weighted : Bool} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

open Finset Comparison.Pivot.Band.MarkRoute
attribute [local instance] Policy.fin

local notation "coords" => heights P V μ hμ weighted

namespace PairSample

def scaledArgument {L : ℕ} (D : Heights n I L) (α : I → ℝ)
    (h : ℕ) (dir : Option Bool) (d : Fin (Full.cap m))
    (y : Option (PairSample m M)) (j : I × Bool) :=
  y.elim 0 (fun x => (2:ℝ)⁻¹ ^ (m-d.val/2) * x.argumentLoss D h d dir α j)

theorem scaledArgument_nonneg {L : ℕ} (D : Heights n I L) (α : I → ℝ)
    (h : ℕ) (dir : Option Bool) (d : Fin (Full.cap m))
    (y : Option (PairSample m M)) (j : I × Bool) :
    0 ≤ scaledArgument D α h dir d y j := by
  cases y with
  | none => exact le_rfl
  | some x => exact mul_nonneg (by positivity) (x.argumentLoss_nonneg ..)

end PairSample

def queryLoss (T : Flow.Tree fullTuple) (j : I × Bool) :=
  ∑ h : Fin (V.H+2), ∑ dir, ∑ d : Fin (Full.cap m), ∑ i : T.Node,
    PairSample.scaledArgument coords α h.val dir d (sampledPair h.val dir d T (T.tupleAt i)) j

theorem queryLoss_nonneg (T : Flow.Tree fullTuple) (j : I × Bool) :
    0 ≤ queryLoss T j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => PairSample.scaledArgument_nonneg ..

theorem queryLoss_term (T : Flow.Tree fullTuple) (j : I × Bool)
    (h : ℕ) (hh : h < V.H+2) (dir : Option Bool) (d : Fin (Full.cap m))
    {u : fullTuple} (hu : 0 < T.count u) :
    PairSample.scaledArgument coords α h dir d (sampledPair h dir d T u) j ≤ queryLoss T j := by
  rw [← T.count_nodes] at hu
  obtain ⟨i,hi⟩ := nonempty_of_sum_ne_zero hu.ne'
  rw [← (mem_filter.mp hi).2]
  unfold queryLoss
  have hnn := PairSample.scaledArgument_nonneg (m := m) (M := M) (coords) α
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hnn ..) (mem_univ (⟨h,hh⟩ : Fin (V.H+2))))
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hnn ..) (mem_univ dir))
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => hnn ..) (mem_univ d))
  exact single_le_sum (f := fun i : T.Node =>
    PairSample.scaledArgument coords α h dir d (sampledPair h dir d T (T.tupleAt i)) j)
      (fun _ _ => hnn ..) (mem_univ i)

variable [Fintype Z] (P) (weight : Z → ℝ) (α)
    (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)

private theorem distribute_sum {J : Type} [Fintype J] (f : J → ℝ) (g : J → Z → Bool → ℝ)
    (he : ∀ j, f j = ∑ z, |weight z| * ∑ b, g j z b) :
    ∑ j, f j = ∑ z, |weight z| * ∑ b, ∑ j, g j z b := by
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum, sum_comm]

include hα
set_option maxHeartbeats 600000 in
theorem pairLoss_queries (T : Flow.Tree fullTuple) :
    pairLoss P V hε hε' μ hμ weighted hn α raw T =
      ∑ z, |weight z| * ∑ b, queryLoss T ((P.addr z).index,b) := by
  unfold pairLoss queryLoss
  apply distribute_sum
  intro h
  apply distribute_sum
  intro dir
  apply distribute_sum
  intro d
  rw [scaledLoss,← T.sum_nodes]
  apply distribute_sum
  intro i
  cases sampledPair h.val dir d T (T.tupleAt i) with
  | none => simp [PairSample.scaledArgument]
  | some x =>
    simp only [PairSample.scaledArgument,Option.elim_some,
      PairSample.loss_addresses P weight α hα,mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun b _ => mul_left_comm ..

end
end IntervalSums.TurnRead.Physical
