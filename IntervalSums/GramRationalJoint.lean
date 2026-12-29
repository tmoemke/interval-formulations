/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramJointSites
public import IntervalSums.GramRationalSite
public import IntervalSums.GramRationalSmall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing joint tests from rational coordinates
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H D k m M : ℕ} {S A I Z Ω B : Type} [Fintype I] [Fintype B] [DecidableEq B]
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} (E : Heights n I H)
    (R : Ω → RankData n H) (seed : PhysicalSeeds m M) (G : B → Site n H m)
    (hg : ∀ b ω, (G b).Realized (R ω)) (ω : Ω) (e : Slice M E G)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)


variable (T : ℕ → ℕ → ℚ) (ht : ∀ h i, (T h i : ℝ) = E.T h i)
include ht

@[macro_inline] def rationalJoint : Test Tuple :=
  Test.allOf fun b =>
    Raw.smallBelow (T (G b).h.val) (G b).lo (G b).h.val 0 0 (G b).d M
      (G b).lo.val ((G b).hi.val+1) (G b).left.val ((G b).right.val+1)
      (Incidence.siteHeader_eq m M E T ht (G b)) (seed (G b).d) (e b)

theorem rationalJoint_eq :
    (rationalJoint E seed G e T ht : Test Tuple) = joint E seed G e := by
  unfold rationalJoint joint
  apply congrArg Test.allOf
  funext b
  exact Raw.smallBelow_eq (T (G b).h.val) _ _ _ _ _ _ _ _ _ _
    (Incidence.siteHeader_eq m M E T ht (G b)) _ _ (ht _)

end IntervalSums.Signed.Gram.Literal

