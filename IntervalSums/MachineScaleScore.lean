/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleEstimate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar score descriptions

A single program evaluates every described score on rational pairs
in the closed unit square. We supply the exact two rational arguments
on tape, including the boundary values needed for corrections.
-/
namespace IntervalSums.Machine
open Enumerate Geometry

variable {ι : Type} {R n H h k q lo hi : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {z : (i : ι) → Z i} {t : ι → PriceData.Tests}
    {code : (i : ι) → Z i → Tape} {score : (i : ι) → Z i → ℚ → ℚ → ℚ}

namespace ScalePT

abbrev UnitArg := {a : ℚ // a ∈ Set.Icc (0:ℚ) 1}
abbrev Job (Z : ι → Type) := (i : ι) × (Z i × UnitArg × UnitArg)

def request (code : (i : ι) → Z i → Tape) (j : Job Z) :=
  Frame.encode (code j.1 j.2.1) (Frame.encode (ratField j.2.2.1.val) (ratField j.2.2.2.val))

def Evaluates (score : (i : ι) → Z i → ℚ → ℚ → ℚ) (code : (i : ι) → Z i → Tape) : Prop :=
  PT (fun j => (request code j).length) (request code)
    (fun j => ratField (score j.1 j.2.1 j.2.2.1.val j.2.2.2.val))

theorem Evaluates.pull {κ : Type} (he : Evaluates score code) (f : κ → ι) :
    Evaluates (fun i => score (f i)) (fun i => code (f i)) :=
  PT.pull he (fun j : Job (fun i => Z (f i)) => ⟨f j.1,j.2⟩)

theorem Evaluates.read {a b : ι → ℚ} (he : Evaluates score code)
    (hc : PT R x (fun i => code i (z i)))
    (ha : PT R x (fun i => ratField (a i))) (hb : PT R x (fun i => ratField (b i)))
    (ha' : ∀ i, a i ∈ Set.Icc (0:ℚ) 1) (hb' : ∀ i, b i ∈ Set.Icc (0:ℚ) 1) :
    PT R x (fun i => ratField (score i (z i) (a i) (b i))) := by
  let idx := fun i : ι => (⟨i,z i,⟨a i,ha' i⟩,⟨b i,hb' i⟩⟩ : Job Z)
  have f := hc.pair (ha.pair hb)
  exact f.comp ((PT.pull he idx).relax f.output)

end ScalePT

theorem PT.scaleCorrection {a b : ι → ℚ} (p : Part)
    (he : ScalePT.Evaluates (fun i => (D i).score) code)
    (hc : PT R x (fun i => code i (z i)))
    (ha : PT R x (fun i => ratField (a i))) (hb : PT R x (fun i => ratField (b i)))
    (ha' : ∀ i, a i ∈ Set.Icc (0:ℚ) 1) (hb' : ∀ i, b i ∈ Set.Icc (0:ℚ) 1) :
    PT R x (fun i => ratField ((D i).correction (z i) p (a i) (b i))) := by
  have one : PT R x (fun _ => ratField 1) := PT.const hc.input _
  have ok : ∀ _ : ι, (1:ℚ) ∈ Set.Icc (0:ℚ) 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  have base := he.read hc one one ok ok
  have left := he.read hc ha one ha' ok
  have right := he.read hc one hb ok hb'
  cases p
  · exact left.subRat base
  · exact right.subRat base
  · exact (((he.read hc ha hb ha' hb').subRat left).subRat right).addRat base

theorem PT.scaleLocalValue (p : Fin 96)
    (he : ScalePT.Evaluates (fun i => (D i).score) code)
    (hc : PT R x (fun i => code i (z i)))
    (hz : PT R x (fun i => ScalePT.row (D i) (z i))) (hk : PT R x (fun i => ticks (k i)))
    (hl : PT R x (fun i => field (lo i))) (hr : PT R x (fun i => field (hi i)))
    (ht : PT R x (fun i => ScalePT.tests (q i) (t i))) :
    PT R x (fun i => ratField ((D i).localValue (lo i) (hi i) ((D i).level (z i))
      (k i) (q i) p (z i) (t i))) := by
  have ok := PT.scalePasses (t := t) (q := q) p hz hk hl hr
    (fun a => ht.testAt a (v := fun _ => 0) (PT.const ht.input _) (fun _ => Nat.zero_le _))
    (fun a => ht.testAt a ht.testLength (fun _ => le_rfl))
  have est := fun a => PT.scaleEstimate p a ht hz.priceLevel hk
  unfold ScalePT.row at hz
  have s := hz.right.right.left
  have a := s.scaleAnswer (est 0) (est 1)
  have b := s.scaleAnswer (est 1) (est 2)
  have value := PT.scaleCorrection (D := D) (get 0 0 p).part he hc a b
    (fun _ => PriceData.answer_mem ..) (fun _ => PriceData.answer_mem ..)
  apply (ok.ite value (PT.const ok.input (ratField 0))).eq
  intro i
  unfold PriceData.localValue
  dsimp only
  split <;> rfl

end IntervalSums.Machine
