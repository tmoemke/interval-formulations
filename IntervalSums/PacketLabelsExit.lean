/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabelsLocal
public import IntervalSums.PacketOwn
public import IntervalSums.PacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Terminal contributions read from one tuple

The local continuation is zero at height zero. It is also zero once
the suffix already determines the entire target label. In either
case the score is a function of the tuple alone, valid for every
subtree with the recorded top tuple.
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
local notation "scoreAt" => bandScore P V hε hε' μ hμ weighted hn weight α raw
local notation "curveAt" => packetCurve P V hε hε' μ hμ weighted hn α raw (W := W)

def Packet.exitCurve (a : saved) (r : a.Roles) :
    Target.Curve n (a.resolution r / 2^r.val.1.val) :=
  Target.constant n (Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2)
    r.property.1) (Nat.two_pow_pos _))

/-- This score has no global rank or continuation argument. -/
def exitScore (weight : Z → ℝ) (t : fullTuple) : ℝ :=
  let a := t.2.2.2.2
  ∑ r : a.Roles,
    if (src a.tuple).2 ≠ none ∧ ¬(0 < level P V a.tuple ∧ a.More r) then
      a.sourcePay weight r
        (bandScore P V hε hε' μ hμ weighted hn weight α raw a.location r (a.exitCurve r))
    else 0

variable {x T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

private theorem curve_stop {a b h : ℕ} (T : Marks.Tree) (hm : 0 < b)
    (hs : h = 0 ∨ b = 1) :
    Target.treeCurve a T h hm = Target.constant a hm := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rcases hs with rfl|rfl
  · cases T <;> simp [Target.treeCurve,Target.constant,Marks.Tree.decode]
  · exact congrArg Fin.val (Subsingleton.elim _ _)

omit [Fintype Z] in
theorem packetCurve_last (a : saved) (r : a.Roles) (ht : x.top.1 = a.tuple)
    (hs : ¬(0 < level P V a.tuple ∧ a.More r)) :
    curveAt a.location r x = a.exitCurve r := by
  unfold packetCurve subtreeCurve Packet.exitCurve
  apply curve_stop
  by_cases hl : 0 < level P V a.tuple
  · right
    have he := le_antisymm r.property.1 (not_lt.mp (fun h => hs ⟨hl,h⟩))
    change a.resolution r / 2^r.val.1.val = 1
    unfold Packet.resolution q
    rw [← he,Nat.div_self (Nat.two_pow_pos _)]
  · left
    rw [Flow.Tree.map_top]
    rw [ht]
    exact Nat.eq_zero_of_not_pos hl

variable (weight)
theorem exit_pay (a : saved) (r : a.Roles)
    (ht : x.top.1 = a.tuple) (hs : ¬(0 < level P V a.tuple ∧ a.More r)) :
    a.sourcePay weight r (scoreAt a.location r (a.exitCurve r)) =
      a.sourcePay weight r (scoreAt a.location r (curveAt a.location r x)) := by
  rw [packetCurve_last a r ht hs]

theorem exitScore_eq_of_tuple (ht : x.top.1 = x.top.2.2.2.2.tuple) :
    exitScore weight x.top =
      let a := x.top.2.2.2.2
      ∑ r : a.Roles,
        if (src a.tuple).2 ≠ none ∧ ¬(0 < level P V a.tuple ∧ a.More r) then
          a.sourcePay weight r (scoreAt a.location r (curveAt a.location r x))
        else 0 := by
  unfold exitScore
  dsimp only
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  · rename_i h
    exact exit_pay weight x.top.2.2.2.2 r ht h.2
  · rfl

variable {weight}
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

theorem VerifierTree.exitScore_eq (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees) :
    exitScore weight x.top =
      let a := x.top.2.2.2.2
      ∑ r : a.Roles,
        if (src a.tuple).2 ≠ none ∧ ¬(0 < level P V a.tuple ∧ a.More r) then
          a.sourcePay weight r (scoreAt a.location r (curveAt a.location r x))
        else 0 := by
  obtain ⟨_,hw⟩ := H.witness x.top (Flow.Tree.count_top_of_mem_subtrees hx)
  exact exitScore_eq_of_tuple weight hw.tuple

end
end IntervalSums.TurnRead.Physical
