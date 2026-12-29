/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPopulationProxy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Population correction at a sampled occurrence

The band population scores telescope to the difference between the
proxy payoff and its zero-source baseline. Each address is charged
with its original signed coefficient exactly at its own target.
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
    {weighted : EndpointMode} {hn : 0 < n} {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "curveOf" => packetCurve P V hε hε' μ hμ weighted hn α raw (W := W)
local notation "forecastAt" => forecast P V hε hε' μ hμ weighted hn α
local notation "codeAt" => forecastCode P V hε hε' μ hμ weighted hn α
local notation "cutAt" => anchorCut P V μ hμ weighted

variable [Fintype Z]
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable {x T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)

set_option quotPrecheck false
local notation "a" => x.top.2.2.2.2
set_option quotPrecheck true

include hx

theorem population_band (hl : (src (a).tuple).2 ≠ none)
    (p : Pattern) (j : Fin ((a).bandCount p)) :
    let r := (a).firstRole p j
    (a).population weight r (paymentScore weight curveOf x r) =
      ∑ z, if (a).startsAt weight p z then weight z * (a).contribution H.ranks p j z else 0 := by
  obtain ⟨_,hw⟩ := H.witness x.top (Flow.Tree.count_top_of_mem_subtrees hx)
  intro r
  let code := codeAt (a).tuple (a).context (a).transcript r
  refine Schedule.weighted_band ((a).schedule weight) (src (a).tuple) r.val hl
    (Scale.levels P V) code (fun _ => rfl) (paymentScore weight curveOf x r)
    ((a).targetLabel H.ranks p) ?_
  intro z hz
  exact eval_packetCurve P V hε hε' μ hμ weighted hn weight α hk raw (a).location r
    H.projected hx hw.tuple hl (code (some z)) hz.2.2.2.2

theorem population_pattern (hl : (src (a).tuple).2 ≠ none) (p : Pattern) :
    (∑ j : Fin ((a).bandCount p), (a).population weight ((a).firstRole p j)
      (paymentScore weight curveOf x ((a).firstRole p j))) =
      ∑ z, if (a).startsAt weight p z then weight z * (a).correction H.ranks p z else 0 := by
  obtain ⟨_,hw⟩ := H.witness x.top (Flow.Tree.count_top_of_mem_subtrees hx)
  simp_rw [H.population_band hx hl p]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : (a).startsAt weight p z
  · simp only [if_pos hz,← mul_sum,(a).sum_contribution H.ranks p (hw.ordered hz)]
  · simp [hz]

/-- Every address uses a unique pattern when one exists. Unlabelled
occurrences, absent arguments on both sides, zero weights, and groups
of zero mass all give zero on both sides. -/
theorem startScore_eq :
    startScore weight x = ∑ z, weight z * (a).proxyScore weight H.ranks z := by
  change (∑ r : (a).Roles, if (src (a).tuple).2 ≠ none ∧ r.val.1.val = 0 then
    (a).population weight r (paymentScore weight curveOf x r) else 0) = _
  by_cases hl : (src (a).tuple).2 ≠ none
  · let f := fun r : (a).Roles => (a).population weight r (paymentScore weight curveOf x r)
    refine Eq.trans ?_ ((sum_startRole (distances P V m (a).tuple) (level P V (a).tuple) f).trans ?_)
    · exact sum_congr rfl fun r _ => if_congr (and_iff_right hl) rfl rfl
    change (∑ p : Pattern, ∑ j : Fin ((a).bandCount p),
      (a).population weight ((a).firstRole p j)
        (paymentScore weight curveOf x ((a).firstRole p j))) = _
    simp_rw [H.population_pattern hx hl]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [Packet.proxyScore,mul_sum]
    exact sum_congr rfl fun p _ => by split <;> simp
  · have he := not_not.mp hl
    simp only [hl,false_and,if_false,Packet.proxyScore_unlabelled _ _ _ he,mul_zero,sum_const_zero]

end VerifierTree

namespace Packet

variable (a : Packet P V hε hε' μ hμ weighted hn α raw W)
    (w : Z → ℝ) (R : RankData n V.H) (z : Z)

omit [Fintype Z] in
theorem startsAt_iff (p : Pattern) :
    a.startsAt w p z ↔
      (src a.tuple).2 ≠ none ∧ w z ≠ 0 ∧
      RankData.level P (Scale.levels P V) z = level P V a.tuple ∧
      (a.schedule w).pattern z = p.val ∧
      (src a.tuple).1.lo.val ≤ (P.addr z).cut.val ∧
      (P.addr z).cut.val ≤ (src a.tuple).1.hi.val := Iff.rfl

def targets (z : Z) :=
  (src a.tuple).2 ≠ none ∧ RankData.level P (Scale.levels P V) z = level P V a.tuple ∧
    (src a.tuple).1.lo.val ≤ (P.addr z).cut.val ∧ (P.addr z).cut.val ≤ (src a.tuple).1.hi.val

/-- The selected argument pattern does not use the objective coefficients. -/
def selection (z : Z) := (a.schedule (fun _ => 0)).pattern z

def proxyCorrection (z : Z) :=
  if hp : a.selection z ≠ fun _ => none then a.correction R ⟨a.selection z,hp⟩ z else 0

omit [Fintype Z] in
theorem proxyCorrection_eq (p : Pattern) (hp : a.selection z = p.val) :
    a.proxyCorrection R z = a.correction R p z := by
  have hn : a.selection z ≠ fun _ => none := hp.symm ▸ p.property
  rw [proxyCorrection,dif_pos hn,show (⟨a.selection z,hn⟩ : Pattern) = p from Subtype.ext hp]

omit [Fintype Z] in
theorem weighted_proxy :
    w z * a.proxyScore w R z =
      if a.targets z then w z * a.proxyCorrection R z else 0 := by
  by_cases ht : a.targets z
  · rw [if_pos ht]
    by_cases hw : w z = 0
    · simp [hw]
    unfold proxyCorrection
    split
    · rename_i hp
      rw [a.proxyScore_eq w R ⟨a.selection z,hp⟩
        ((a.startsAt_iff w z _).mpr ⟨ht.1,hw,ht.2.1,rfl,ht.2.2⟩)]
    · rename_i hp
      rw [a.proxyScore_none w R (not_not.mp hp)]
  · rw [if_neg ht,a.proxyScore_zero w R (fun p h => ht
      ⟨h.1,h.2.2.1,h.2.2.2.2⟩),mul_zero]

end Packet

namespace VerifierTree

variable {x T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T) (hx : x ∈ T.subtrees)

include hx

theorem startScore_target :
    startScore weight x =
      ∑ z, if x.top.2.2.2.2.targets z then
        weight z * x.top.2.2.2.2.proxyCorrection H.ranks z else 0 := by
  rw [H.startScore_eq hx]
  exact sum_congr rfl fun z _ => Packet.weighted_proxy _ _ _ z

end VerifierTree
end
end IntervalSums.TurnRead.Physical
