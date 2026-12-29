/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalCompressed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating the four sites from their computed level
-/
namespace IntervalSums.Signed.Gram.Literal
open Upper Upper.NamedKey Upper.NamedKey.GridFit TurnRead.Physical TurnRead.Physical.Direct

variable {n m : ℕ}

def sitesAtHeight (H h : ℕ) (hh : h ≤ H) (τ : PairTag n H m)
    (p : Bool → Option Bool) (a : Bool × Bool) : Site n H m :=
  let v := τ.1.2.2.2.2.2
  let i : Fin (H+1) := ⟨h,Nat.lt_succ_of_le hh⟩
  let base : Site n H m := ⟨i,none,PatternRoles.singleton m,v.1,v.2,v.1,v.2⟩
  let s := if a.1 then τ.1.1 else p
  ((s a.2).bind (τ.2.1 a.2)).getD base

variable {S A I Z : Type} [Fintype I] (P : Instance n A S I Z) {ε : ℝ}
    (V : Scale.Reduction n (Scale.scales P) ε) (z : Z)
    (τ : PairTag n V.H m) {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w)

theorem F_le : F.level z ≤ V.H := by
  rw [F.level_eq]
  exact (Scale.levels P V).height_le _

theorem sitesAtHeight_eq (p : Bool → Option Bool) :
    sitesAtHeight V.H (F.level z) (F_le P V z F) τ p = pairSites P V z τ p :=
  sitesAt_eq P V z τ F p

end IntervalSums.Signed.Gram.Literal
