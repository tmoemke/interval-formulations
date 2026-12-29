/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted coordinates of the three cuts

Each price record contains a level, a rational weight, a reduced scale,
and three cut positions. Only records at the requested level contribute to
a coordinate. All four sums are over a complete enumeration of the addresses.
-/
namespace IntervalSums.Machine
open Enumerate

section
variable {n H : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {L : Levels I H} {w : Z → ℝ} (D : PriceData P L w)

def ScalePT.cuts (f : Fin 3 → ℕ) : Tape :=
  Frame.encode (field (f 0)) (Frame.encode (field (f 1)) (field (f 2)))

def ScalePT.row (z : Z) :=
  Frame.encode (field (D.level z)) (Frame.encode (ratField (D.weight z))
    (Frame.encode (ratField (D.scale z)) (ScalePT.cuts (fun a => D.cuts a z))))

def ScalePT.prices (zs : Input Z) := table (ScalePT.row D) zs.data
end

variable {ι : Type} {R n H e t m lo hi : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {z : (i : ι) → Z i}

theorem PT.scaleCut {f : ι → Fin 3 → ℕ} (a : Fin 3)
    (h : PT R x (fun i => ScalePT.cuts (f i))) :
    PT R x (fun i => field (f i a)) := by
  unfold ScalePT.cuts at h
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha with rfl | rfl | rfl
  · exact h.left
  · exact h.right.left
  · exact h.right.right

theorem PT.levelMass (h : PT R x (fun i => ScalePT.row (D i) (z i)))
    (he : PT R x (fun i => field (e i))) :
    PT R x (fun i => ratField |heightWeight (D i).level (D i).weight (e i) (z i)|) := by
  unfold ScalePT.row at h
  exact ((h.left.decNatEq he).decRat h.right.left (b := fun _ => 0)
    (PT.const h.input _)).absRat

variable [∀ i, Fintype (Z i)]

theorem PT.scaleMass (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (he : PT R x (fun i => field (e i))) :
    PT R x (fun i => ratField (∑ z, |heightWeight (D i).level (D i).weight (e i) z|)) := by
  unfold ScalePT.prices at h
  let idx := fun j : StepIndex (fun i => (zs i).data) => j.1
  have a := h.localInput
  exact PT.sumInput zs h _ (PT.levelMass a.left (a.right.comp (he.pull idx)))

theorem PT.scaleBelow (a : Fin 3) (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (he : PT R x (fun i => field (e i))) (ht : PT R x (fun i => field (t i))) :
    PT R x (fun i => ratField (∑ z, if (D i).cuts a z < t i then
      |heightWeight (D i).level (D i).weight (e i) z| else 0)) := by
  unfold ScalePT.prices at h
  let idx := fun j : StepIndex (fun i => (zs i).data) => j.1
  have v := h.localInput
  have mass := PT.levelMass v.left (v.right.comp (he.pull idx))
  have r := v.left
  unfold ScalePT.row at r
  have before := (PT.scaleCut a r.right.right.right).ltNat (v.right.comp (ht.pull idx))
  exact PT.sumInput zs h _ (before.decRat mass (b := fun _ => 0) (PT.const v.input _))

theorem PT.scaleCoord (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => field (n i))) (he : PT R x (fun i => field (e i)))
    (ht : PT R x (fun i => field (t i))) :
    PT R x (fun i => ratField ((D i).coords.eval (e i) (t i))) := by
  have m := hn.natRat.divRat (h.scaleMass he)
  have f := fun a => PT.scaleBelow a h he ht
  apply (ht.natRat.addRat (m.mulRat (((f 0).addRat (f 1)).addRat (f 2)))).eq
  intro i
  simp only [PriceData.coords,coordinates,coord,Fin.sum_univ_three]

end IntervalSums.Machine
