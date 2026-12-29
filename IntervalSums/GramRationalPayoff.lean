/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabelsRank
public import IntervalSums.RationalFee
public import IntervalSums.EnumerateArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational target score for reported labels

An absent side contributes the constant one. When both sides are
absent the same computation gives the base score.
-/
namespace IntervalSums.Signed.Gram.Raw
open Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Enumerate

variable {n H : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {L : Levels I H} {w : Z → ℝ}

def rationalArgument (h : ℕ) (scale : ℚ) (sel : Bool → Option Bool)
    (q : ℕ) (b : Bool) (v u : ℕ) : ℚ :=
  match sel b with
  | none => 1
  | some neighbor => min 1 (max 0 ((2^h / scale / q) *
      ((if b then (u:ℚ) - v else (v:ℚ) - u) + (if neighbor then q else 0))))

theorem rationalArgument_mem (h : ℕ) (scale : ℚ) (sel : Bool → Option Bool)
    (q : ℕ) (b : Bool) (v u : ℕ) :
    rationalArgument h scale sel q b v u ∈ Set.Icc (0:ℚ) 1 := by
  unfold rationalArgument
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem rationalArgument_eq (h : ℕ) (s : ℚ) (i : I) (hh : h = L.height i)
    (hs : (s:ℝ) = L.scale i) (p : Pattern) (q : ℕ) (b : Bool) (v u : ℕ) :
    (rationalArgument h s p.val q b v u : ℝ) = Target.argument L p q i b v u := by
  unfold rationalArgument Target.argument
  cases he : p.val b with
  | none => exact Rat.cast_one
  | some a => cases b <;> cases a <;> simp [Target.step,clip,hh,hs]

@[macro_inline] def reported (F : PriceData P L w) (sel : Bool → Option Bool)
    (q : ℕ) (z : Z) (v u u' : ℕ) : ℚ :=
  F.score z (rationalArgument (F.level z) (F.scale z) sel q false v u)
    (rationalArgument (F.level z) (F.scale z) sel q true v u')

theorem reported_eq (F : PriceData P L w) (p : Pattern) (q : ℕ) (z : Z) (v u u' : ℕ) :
    (reported F p.val q z v u u' : ℝ) = Target.payoff P L p q z v u u' := by
  have hh : F.level z = L.height (P.addr z).index := congrFun F.level_eq z
  rw [reported,F.score_eq _ _ _ (rationalArgument_mem ..) (rationalArgument_mem ..),
    rationalArgument_eq _ _ _ hh (F.scale_eq z),
    rationalArgument_eq _ _ _ hh (F.scale_eq z)]
  rfl

theorem reported_none (F : PriceData P L w) (q : ℕ) (z : Z) (v u u' : ℕ) :
    (reported F (fun _ => none) q z v u u' : ℝ) = (P.addr z).score.eval 1 1 := by
  have he : (1:ℚ) ∈ Set.Icc (0:ℚ) 1 := ⟨zero_le_one,le_rfl⟩
  simpa only [Rat.cast_one] using! F.score_eq z 1 1 he he

end IntervalSums.Signed.Gram.Raw
