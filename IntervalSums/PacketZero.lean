/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabelsRank

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The value with both source counts set to zero

Only band zero carries this term. The target label is exact at a stop,
so no samples of addresses or marks are used in paying it there.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles
noncomputable section

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (weight : Z → ℝ) (R : RankData n V.H)

def baseTariff (h : ℕ) (p : Pattern) (q l : ℕ) (z : Z) :=
  if l = 0 then PairAddress.signed weight
    (fun u => Target.payoff P (Scale.levels P V) p q u
      (Target.bucket q h (R.r (P.addr u).cut)) 0 0 - (P.addr u).score.eval 1 1) (some z)
  else 0

end
end IntervalSums.TurnRead.Physical
