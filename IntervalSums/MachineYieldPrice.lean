/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldTags
public import IntervalSums.MachineOrdCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Evaluating the clipped rational payoff encoded by an output tag -/
namespace IntervalSums.Machine.Yield
open Signed.Gram TurnRead.Physical.Direct Words.Threshold

variable {ι : Type} {R n H h l m q v u : ι → ℕ} {x : ι → Tape}
    {s : ι → ℚ} {sel : ι → Bool → Option Bool}

theorem argument (b : Bool) (hh : PT R x (fun i => ticks (h i)))
    (hs : PT R x (fun i => ratField (s i)))
    (hw : PT R x (fun i => Catalog.opt (fun a => [a]) (sel i b)))
    (hq : PT R x (fun i => field (q i))) (hv : PT R x (fun i => field (v i)))
    (hu : PT R x (fun i => field (u i))) :
    PT R x (fun i => ratField (Raw.rationalArgument (h i) (s i) (sel i) (q i) b (v i) (u i))) := by
  have two : PT R x (fun _ => ratField 2) := PT.const hh.input _
  have f := ((two.powRat hh).divRat hs).divRat hq.natRat
  have d : PT R x (fun i => ratField (if b then (u i:ℚ) - v i else (v i:ℚ) - u i)) := by
    cases b
    · exact hv.natRat.subRat hu.natRat
    · exact hu.natRat.subRat hv.natRat
  apply hw.byOption
  · intro κ ix he
    exact (PT.const (hh.input.pull ix) (ratField 1)).eq fun i => by
      simp only [Function.comp_apply,Raw.rationalArgument,he]
  · intro κ ix a he ha
    have r : PT (R ∘ ix) (x ∘ ix) (fun i => ratField (if a i then (q (ix i):ℚ) else 0)) :=
      (ha.ite (hq.natRat.pull ix) (PT.const ha.input (ratField 0))).eq (by
        intro i; cases a i <;> rfl)
    exact ((f.pull ix).mulRat ((d.pull ix).addRat r)).clampRat.eq fun i => by
      simp only [Function.comp_apply,Raw.rationalArgument,he,Nat.cast_ite,Nat.cast_zero]

variable {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → Enumerate.PriceData (P i) (L i) (w i)}
    {z : (i : ι) → Z i} {code : (i : ι) → Z i → Tape}
    {τ : (i : ι) → Tag (n i) (m i)}

theorem price
    (he : ScalePT.Evaluates (fun i => (D i).score) code)
    (hc : PT R x (fun i => code i (z i)))
    (ha : PT R x (fun i => ScalePT.row (D i) (z i)))
    (hh : PT R x (fun i => ticks ((D i).level (z i))))
    (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => name (τ i)))
    (hl : PT R x (fun i => ticks (Raw.bands (H i) (m i) ((D i).level (z i))
      (τ i).2.1 (τ i).1)))
    (hd : ∀ b, PT R x (fun i => ticks (Raw.distance (H i) (m i)
      ((D i).level (z i)) (τ i).2.1 (τ i).1 b).val)) :
    PT R x (fun i => ratField (Literal.price (D i) (z i) (τ i))) := by
  unfold ScalePT.row at ha
  unfold name at ht
  have input := fun b => argument b hh ha.right.right.left (atSide ht.left b)
    hl.powTwo ht.right.right.left.countNat ((atSide ht.right.right.right.left b).countNat.divNat
      ((tick_sub hm (Catalog.half_pt (hd b))).powTwo.divNat hl.powTwo))
  exact he.read hc (input false) (input true) (fun _ => Raw.rationalArgument_mem ..)
    (fun _ => Raw.rationalArgument_mem ..)

end IntervalSums.Machine.Yield
