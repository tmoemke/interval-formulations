/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketEstimate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An exact-anchor regime independent of the objective norm

If the coordinate separates every tested anchor from the subdivision
cells, both certificate loss and ambiguity vanish. Comparison bounds
then depend on the objective through its absolute mass only.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]

structure ExactAnchors (d : Heights n I H) (m M : ℕ) : Prop where
  membership : ∀ (R : RankData n H) (v : I) (b : Bool) (j : ℕ) (l : Fin (Full.cap m)),
    l.val / 2 < m →
      certAt R d (d.levels.height v) j (Certification.endpoint d v b) l M
  ambiguity : ∀ (R : RankData n H) (k : ℕ) (v : I), Ambiguity.error R d m M k v = 0

def AnchorCase (d : Heights n I H) (ν : I → ℝ) (p : Mixed.Exponent) (m M : ℕ) :=
  (d.μ = ν ∧ ((d.weighted = true ∧ Anchor.AtMost M p) ∨
    (d.weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))) ∨ ExactAnchors d m M

namespace ExactAnchors
variable (d : Heights n I H) (hx : ExactAnchors d m M)
    (P : Instance n A S I Z) [Fintype Z] (w : Z → ℝ)
include hx

theorem lost_zero (hq : d.query = P.query) (R : RankData n H) :
    lostMass R P d m M w = 0 := by
  refine sum_eq_zero fun z _ => if_neg ?_
  rintro ⟨b,l,hl,_,h⟩
  have he : Certification.endpoint d (P.addr z).index b = endpointCut P z b := by
    rw [Certification.endpoint,hq]
    rfl
  apply h
  rw [← he]
  exact hx.membership _ _ _ _ _ hl

theorem ambiguity_zero (R : RankData n H) :
    Ambiguity.expenses R d P m M w = R.penalty P d.levels w m / 18 := by
  simp only [Ambiguity.expenses,Ambiguity.cost,hx.ambiguity,sum_const_zero,mul_zero,add_zero]

end ExactAnchors

end
end IntervalSums.TurnRead.Physical
