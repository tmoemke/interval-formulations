/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleAll
public import IntervalSums.MachineOrdCases
public import IntervalSums.RationalChecks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing finite grid names and reading cells

A name is absent or consists of an exponent and an origin. Only the
exponent is unary. Equality of names is a comparison of their tapes.
-/
namespace IntervalSums.Machine
open Enumerate Packets Protocol

namespace ScalePT

def name := Catalog.opt (pairKey ticks field)

theorem name_inj : Function.Injective name := by
  apply Catalog.opt_inj
  apply Catalog.pair_inj
  · intro a b h
    simpa [ticks] using congrArg List.length h
  · exact Codec.nat.injective

end ScalePT

variable {ι : Type} {R n m e k d l u v r : ι → ℕ} {x : ι → Tape}
    {T : ι → ℕ → ℚ} {tag : (i : ι) → Protocol.Tag (n i) (m i)}
    {g g' : ι → Option (ℕ × ℕ)} {hdr : (i : ι) → Header (n i)}

theorem PT.tagHeader (ht : PT R x (fun i => Catalog.tag (tag i)))
    (hk : PT R x (fun i => ticks (k i))) (hd : PT R x (fun i => ticks (d i)))
    (hk' : ∀ i, k i < Full.cap (m i)) (hd' : ∀ i, d i ≤ k i + (m i - k i/2)) :
    PT R x (fun i => Catalog.header (getHeader (tag i) (k i) (d i))) := by
  unfold Catalog.tag pairKey Catalog.headers Catalog.vec at ht
  have bound (i) : d i < 2 * Full.cap (m i) := by
    have := hk' i
    have := hd' i
    unfold Full.cap at *
    omega
  have a := ht.right.left.finIndex (v := fun i => ⟨k i,hk' i⟩) hk
  exact (a.finIndex (v := fun i => ⟨d i,bound i⟩) hd).eq
    (fun i => by simp [getHeader,hk' i,bound i])

theorem PT.nameOfHeader (hh : PT R x (fun i => Catalog.header (hdr i)))
    (ha : PT R x (fun i => ratField (T i (l i)))) :
    PT R x (fun i => ScalePT.name (headerName (T i) (l i) (hdr i))) := by
  unfold Catalog.header at hh
  apply hh.byOption
  · intro κ idx h
    exact (PT.const (hh.input.pull idx) [false]).eq (fun j => by
      dsimp only [Function.comp_apply]
      rw [h]; rfl)
  · intro κ idx a h v
    unfold pairKey Catalog.fin at v
    have two : PT _ _ (fun _ => ratField 2) := PT.const v.input _
    have ofst := ((ha.pull idx).divRat (two.powRat v.left)).floorRat
    have bit := v.right.ite (PT.const v.input (field 1)) (PT.const v.input (field 0))
    have shift : PT (R ∘ idx) (x ∘ idx) (fun j => field (if (a j).2 then 1 else 0)) :=
      bit.eq (fun j => by cases (a j).2 <;> rfl)
    apply ((PT.const v.input [true]).append (v.left.pair (ofst.subNat shift))).eq
    intro j
    dsimp only [Function.comp_apply]
    rw [h]
    rfl

theorem PT.originGrid (ha : PT R x (fun i => ratField (T i (l i))))
    (hb : PT R x (fun i => ratField (T i (u i-1+1)))) :
    PT R x (fun i => ScalePT.name (originName (T i) (l i) (u i))) := by
  have s := (hb.subRat ha).ceilRat.tickClog
  have two : PT R x (fun _ => ratField 2) := PT.const ha.input _
  exact (PT.const ha.input [true]).append (s.pair (ha.divRat (two.powRat s)).floorRat)

theorem PT.sameGrid (h : PT R x (fun i => ScalePT.name (g i)))
    (h' : PT R x (fun i => ScalePT.name (g' i))) :
    TestsPT R x (fun i => g i = g' i) := by
  apply (h.same h').eq
  intro i
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,ScalePT.name_inj.eq_iff,ScalePT.bit_true]

theorem PT.readGrid (hg : PT R x (fun i => ScalePT.name (g i)))
    (hr : PT R x (fun i => field (r i))) (hv : PT R x (fun i => ratField (T i (v i)))) :
    PT R x (fun i => field (Enumerate.lookup (T i) (r i) (g i) (v i))) := by
  unfold ScalePT.name at hg
  apply hg.byOption
  · intro κ idx h
    exact (PT.const (hg.input.pull idx) (field 0)).eq (fun j => by
      dsimp only [Function.comp_apply]
      rw [h]; rfl)
  · intro κ idx a h t
    unfold pairKey at t
    have two : PT _ _ (fun _ => ratField 2) := PT.const t.input _
    have z := two.powRat t.left
    have diff := (hv.pull idx).subRat (t.right.natRat.mulRat z)
    apply (diff.divRat (z.divRat (hr.pull idx).natRat)).floorRat.eq
    intro j
    dsimp only [Function.comp_apply]
    rw [h]
    rfl

end IntervalSums.Machine
