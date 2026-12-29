/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTruePrice
public import IntervalSums.PacketLabelsExit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Unbiased terminal prices at a fixed input

The product draw at a packet supplies the original address law in
each incoming slot. No conditioning on descendants is required.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Parallel
open Classical Flow Flow.System GridFit GridFit.Draw Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M B : Type}
    {L : Layout n m P r e Ω J} {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} (p : Parallel s roles c k h)

variable [Fintype R] [DecidableEq R]
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)


include hμ hv in
theorem source_average (ω : Ω) (a : R) [Nonempty (p.I a ⊕ p.C a)]
    (f : PairMarked (p.X a) (q k h (roles a)) (roles a).2.2.val → ℝ) :
    (Law.together (p.draws μ v)).avg
      (fun z => (Law.uniform (p.I a ⊕ p.C a)).avg (fun i => f ((p.truth ω z a).source i))) =
    (((μ a).bind (v a)).map (p.code ω a)).avg f := by
  let e : Unit ↪ R := ⟨fun _ => a,fun _ _ _ => Subsingleton.elim _ _⟩
  let pay := fun x : p.One a =>
    (Law.uniform (p.I a ⊕ p.C a)).avg (fun i => f ((p.pair ω a x).source i))
  have he : (Law.together (p.draws μ v)).avg (fun z => pay (z a)) =
      (p.draws μ v a).avg pay := by
    simpa [e] using Law.together_select (p.draws μ v) e (p.draws_normal μ v hμ hv) (fun _ => pay)
  refine he.trans ?_
  refine (Draw.pair_parent_law _ _ _ _ _ _ (p.order a) (μ a) (v a) (hv a)
    (fun z => (Law.uniform (p.I a ⊕ p.C a)).avg fun i => f (z i))).trans ?_
  exact Law.iid_mean (((μ a).bind (v a)).map (p.code ω a)) (Law.bind_normal (hμ a) (hv a)) f

end
end IntervalSums.Upper.NamedKey.PatternRoles.Parallel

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

def trueExit (ω : Samples P V) (weight : Z → ℝ) (t : fullTuple) : ℝ :=
  let a := t.2.2.2.2
  ∑ r : a.Roles,
    if (src a.tuple).2 ≠ none ∧ ¬(0 < level P V a.tuple ∧ a.More r) then
      a.truePay weight ω r
        (bandScore P V hε hε' μ hμ weighted hn weight α raw a.location r (a.exitCurve r))
    else 0

end
end IntervalSums.TurnRead.Physical
