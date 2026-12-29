/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPairTag
public import IntervalSums.GramSiteBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Joint tests for a fixed list of realized sites
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions TurnRead.Physical.Direct
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H D k m M : ℕ} {S A I Z Ω B : Type} [Fintype I] [Fintype B] [DecidableEq B]
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} (E : Heights n I H)
    (R : Ω → RankData n H) (seed : PhysicalSeeds m M) (G : B → Site n H m)
    (hg : ∀ b ω, (G b).Realized (R ω)) (ω : Ω) (e : Slice M E G)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def joint : Test Tuple :=
  Test.allOf fun b => Raw.readerBelow (E.T (G b).h.val) (G b).lo (G b).h.val 0 0
    (seed (G b).d) (Origin.restoreRaw (E.T (G b).h.val) (e b))

theorem joint_states : (joint E seed G e : Test Tuple).states ≤
    (2^(6*2^m+12))^Fintype.card B := by
  apply Test.states_all
  intro b
  exact Raw.readerBelow_states ..

theorem joint_signs : Signs (joint E seed G e : Test Tuple) := by
  apply Test.signs_all
  intro b
  exact Signs.ofBits (Raw.readerBelow_bits ..)

theorem joint_value {y : Flow.Tree (Decor P X δ H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = (R ω).r i) (hm : m ≤ k) :
    ((joint E seed G e).eval y : ℝ) = sliceEntries E R seed G hg ω e := by
  rw [joint,Test.eval_all,Rat.cast_prod,sliceEntries,Origin.rawProduct]
  apply Finset.prod_congr rfl
  intro b _
  have he := congrArg (fun A : Origin M Unit (G b).d => A.z ())
    (joint_point E R seed G hg b ω)
  exact Raw.readerAt_value (E.T (G b).h.val) (G b).lo (G b).h.val
    (jointOrigin E R seed G hg b) ω (Origin.restoreRaw (E.T (G b).h.val) (e b)) hx hr
    (G b).h.isLt.le ((Nat.sub_le _ _).trans hm) he

end
end IntervalSums.Signed.Gram.Literal

