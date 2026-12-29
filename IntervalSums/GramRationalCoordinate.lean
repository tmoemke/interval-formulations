/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockCoordinates
public import IntervalSums.EnumerateArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational coordinates for the two endpoints of every query

Weights are counted with multiplicity two, including when both
endpoints agree. The all-physical case needs no divisions.
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Upper.NamedKey.ExpandedPositions Enumerate

variable {n H : ℕ} {I : Type} [Fintype I]

def coordinate (n : ℕ) (level : I → ℕ) (μ : I → ℚ) (anchor : I × Bool → ℕ)
    (weighted : Bool) (h t : ℕ) : ℚ :=
  let w := fun i => if level i = h then μ i else 0
  let mass := ∑ i, w i
  if weighted ∧ 0 < mass then
    (t:ℚ) + n/mass * ∑ j : I × Bool, if anchor j < t then |w j.1| else 0
  else (t:ℚ)

theorem coordinate_eq (E : Heights n I H) (level : I → ℕ) (μ : I → ℚ)
    (anchor : I × Bool → ℕ) (weighted : Bool)
    (hl : ∀ i, level i = E.levels.height i) (hμ : ∀ i, (μ i:ℝ) = E.μ i)
    (ha : ∀ j, anchor j = E.anchor j)
    (hw : weighted = true ↔ E.weighted = true) (h t : ℕ) :
    (coordinate n level μ anchor weighted h t : ℝ) = E.T h t := by
  classical
  let w := fun i => if level i = h then μ i else 0
  have he (i : I) : (w i:ℝ) = if E.levels.height i = h then E.μ i else 0 := by
    simp [w,hl,hμ,apply_ite Rat.cast]
  have hm : ((∑ i, w i : ℚ):ℝ) = E.mass h := by simp only [Rat.cast_sum,he,Heights.mass]
  have hu : (0:ℚ) < ∑ i, w i ↔ (0:ℝ) < E.mass h := by
    rw [← hm]
    exact_mod_cast Iff.rfl
  change ((if weighted ∧ 0 < ∑ i, w i then
      (t:ℚ) + n/(∑ i, w i) * ∑ j : I × Bool, if anchor j < t then |w j.1| else 0
    else (t:ℚ) : ℚ):ℝ) = _
  rw [apply_ite Rat.cast,Heights.T]
  refine if_congr (and_congr hw hu) ?_ (by simp)
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,hm,Anchor.coord,
    Grid.massBelow]
  simp only [Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_abs,ha,he,Heights.weight]

def endpointBits (b i : ℕ) := b+2+(b+1+(i*b+1)+(i*2*b+1))

theorem coordinate_bits {b : ℕ} (hn : n ≤ 2^b)
    (level : I → ℕ) {μ : I → ℚ} (hμ : ∀ i, Bits b (μ i)) (anchor : I × Bool → ℕ)
    (weighted : Bool) (h t : ℕ) (ht : t ≤ n+1) :
    Bits (endpointBits b (Fintype.card I)) (coordinate n level μ anchor weighted h t) := by
  let w := fun i => if level i = h then μ i else 0
  have hw (i : I) : Bits b (w i) := by
    unfold w
    split
    · exact hμ i
    exact Bits.zero.mono (hμ i).pos
  have ha := Bits.sum univ w (fun i _ => hw i)
  have hc : Bits (Fintype.card I*2*b+1)
      (∑ j : I × Bool, if anchor j < t then |w j.1| else 0) := by
    apply Bits.mono (Bits.sum (b:=b) _ _ ?_)
    · rw [card_univ,Fintype.card_prod,Fintype.card_bool]
    intro j _
    split
    · exact (hw j.1).absolute
    exact Bits.zero.mono (hμ j.1).pos
  have ht' : t ≤ 2^(b+1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
  rw [card_univ] at ha
  unfold coordinate
  dsimp only
  split
  · exact (Bits.nat ht').add (((Bits.nat hn).div ha).mul hc)
  exact (Bits.nat ht').mono (by unfold endpointBits; omega)

end IntervalSums.Signed.Gram.Raw
