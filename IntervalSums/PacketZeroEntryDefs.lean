/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPopulation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restoring the zero-source score at a target

A nonempty set of bands carries its zero-source term in band zero.
At resolution one the target label is already zero, so that term
can be read from the tuple even though no band exists. With neither
argument active, the proxy payoff is simply the score at (1,1).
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
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

namespace Packet

variable (a : Packet P V hε hε' μ hμ weighted hn α raw W)
    (R : RankData n V.H) (p : Pattern) (z : Z)

def proxyPayoff (z : Z) :=
  if hp : a.selection z ≠ fun _ => none then
    let p : Pattern := ⟨a.selection z,hp⟩
    Target.payoff P (Scale.levels P V) p (2^a.bandCount p) z (a.targetLabel R p z)
      (a.proxyLabel p false z) (a.proxyLabel p true z)
  else (P.addr z).score.eval 1 1

theorem proxyPayoff_none (hp : a.selection z = fun _ => none) :
    a.proxyPayoff R z = (P.addr z).score.eval 1 1 :=
  dif_neg (not_not.mpr hp)

theorem proxyPayoff_eq (hp : a.selection z = p.val) :
    a.proxyPayoff R z =
      Target.payoff P (Scale.levels P V) p (2^a.bandCount p) z (a.targetLabel R p z)
        (a.proxyLabel p false z) (a.proxyLabel p true z) := by
  have hn : a.selection z ≠ fun _ => none := hp.symm ▸ p.property
  rw [proxyPayoff,dif_pos hn,show (⟨a.selection z,hn⟩ : Pattern) = p from Subtype.ext hp]

def baseDifference (z : Z) :=
  Target.payoff P (Scale.levels P V) p (2^a.bandCount p) z (a.targetLabel R p z) 0 0 -
    (P.addr z).score.eval 1 1

def startAdjustment (z : Z) :=
  if hp : a.selection z ≠ fun _ => none then
    let p : Pattern := ⟨a.selection z,hp⟩
    if 0 < a.bandCount p then a.baseDifference R p z else 0
  else 0

def unitAdjustment (z : Z) :=
  if hp : a.selection z ≠ fun _ => none then
    let p : Pattern := ⟨a.selection z,hp⟩
    if a.bandCount p = 0 then
      Target.payoff P (Scale.levels P V) p 1 z 0 0 0 - (P.addr z).score.eval 1 1
    else 0
  else 0

theorem unit_targetLabel (hd : a.bandCount p = 0) : a.targetLabel R p z = 0 := by
  unfold targetLabel
  rw [hd,pow_zero]
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Target.bucket_lt one_pos _ _))

theorem baseDifference_unit (hd : a.bandCount p = 0) :
    a.baseDifference R p z =
      Target.payoff P (Scale.levels P V) p 1 z 0 0 0 - (P.addr z).score.eval 1 1 := by
  rw [baseDifference,a.unit_targetLabel R p z hd,hd,pow_zero]

theorem adjustment_eq (hp : a.selection z = p.val) :
    a.unitAdjustment z + a.startAdjustment R z = a.baseDifference R p z := by
  have hn : a.selection z ≠ fun _ => none := hp.symm ▸ p.property
  rw [unitAdjustment,startAdjustment,dif_pos hn,dif_pos hn,
    show (⟨a.selection z,hn⟩ : Pattern) = p from Subtype.ext hp]
  dsimp only
  rcases Nat.eq_zero_or_pos (a.bandCount p) with hd|hd
  · rw [if_pos hd,if_neg (not_lt.mpr hd.le),add_zero,a.baseDifference_unit R p z hd]
  · rw [if_neg hd.ne',if_pos hd,zero_add]

theorem proxyPayoff_balance :
    a.unitAdjustment z + a.startAdjustment R z + a.proxyCorrection R z =
      a.proxyPayoff R z - (P.addr z).score.eval 1 1 := by
  by_cases hp : a.selection z ≠ fun _ => none
  · let p : Pattern := ⟨a.selection z,hp⟩
    rw [a.adjustment_eq R p z rfl,a.proxyCorrection_eq R z p rfl,
      a.proxyPayoff_eq R p z rfl,baseDifference,correction]
    ring
  · rw [unitAdjustment,startAdjustment,proxyCorrection,proxyPayoff,
      dif_neg hp,dif_neg hp,dif_neg hp,dif_neg hp,zero_add,zero_add,sub_self]

end Packet

/-- Only the explicitly zero-band case is charged here. -/
def unitBase [Fintype Z] (weight : Z → ℝ) (a : saved) : ℝ :=
  ∑ z, if a.targets z then weight z * a.unitAdjustment z else 0

end
end IntervalSums.TurnRead.Physical
