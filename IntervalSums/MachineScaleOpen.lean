/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleHeader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying fresh grids and reading inherited grids
-/
namespace IntervalSums.Machine
open Enumerate Packets Protocol Geometry Words.Dimensions Words.Threshold

variable {ι : Type} {R n H e m k d l j u v r : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {tag : (i : ι) → Protocol.Tag (n i) (m i)}
    [∀ i, Fintype (Z i)]

theorem PT.tagGrid (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (he : PT R x (fun i => ticks (e i))) (hl : PT R x (fun i => ticks (l i)))
    (hk : PT R x (fun i => ticks (k i))) (hd : PT R x (fun i => ticks (d i)))
    (hk' : ∀ i, k i < Full.cap (m i)) (hd' : ∀ i, d i ≤ k i + (m i - k i/2)) :
    PT R x (fun i => ScalePT.name ((D i).coords.name (tag i) (e i) (l i) (k i) (d i))) := by
  have y := tick_sub (tick_add he hd) hk
  have u := ht.tagHeader hk hd hk' hd'
  exact u.nameOfHeader (T := fun i => (D i).coords.eval (e i+d i-k i))
    (l := l) (h.scaleCoord hn.countNat y.countNat hl.countNat)

theorem PT.tagRead (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (he : PT R x (fun i => ticks (e i))) (hl : PT R x (fun i => ticks (l i)))
    (hk : PT R x (fun i => ticks (k i))) (hd : PT R x (fun i => ticks (d i)))
    (hk' : ∀ i, k i < Full.cap (m i)) (hd' : ∀ i, d i ≤ k i + (m i - k i/2))
    (hv : PT R x (fun i => ticks (v i))) :
    PT R x (fun i => field (grid (P i) (L i) (w i) (tag i) (e i) (l i) (k i) (d i) (v i))) := by
  have name := h.tagGrid hn ht he hl hk hd hk' hd'
  have y := tick_sub (tick_add he hd) hk
  have val := h.scaleCoord hn.countNat y.countNat hv.countNat
  apply (name.readGrid (T := fun i => (D i).coords.eval (e i+d i-k i))
    (v := v) (hm.scalarPrecision hk.countNat) val).eq
  intro i
  rw [(D i).coords.eval_eq]

theorem PT.checkOpen (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (he : PT R x (fun i => ticks (e i))) (hl : PT R x (fun i => ticks (l i)))
    (hu : PT R x (fun i => ticks (u i))) :
    TestsPT R x (fun i => opens (P i) (L i) (w i) (tag i) (e i) (l i) (u i)) := by
  let f := fun i a => a ≤ e i → (D i).coords.name (tag i) (e i) (l i) a 0 =
    originName ((D i).coords.eval (e i-a)) (l i) (u i)
  apply (hm.scalarCap.everyRange f ?_).iffBit (fun i => (D i).coords.opens_iff ..)
  intro κ idx a y ha base ka
  have g := base.comp (h.pull idx)
  have size := base.comp (hn.pull idx)
  have height := base.comp (he.pull idx)
  have start := base.comp (hl.pull idx)
  have last := (base.comp (hu.pull idx)).countNat
  have one : PT _ _ (fun _ => field 1) := PT.const base.input _
  have level := (tick_sub height ka).countNat
  have left := g.scaleCoord size.countNat level start.countNat
  have right := g.scaleCoord size.countNat level ((last.subNat one).addNat one)
  have origin := PT.originGrid (T := fun i => (D (idx i)).coords.eval (e (idx i) - a i))
    (u := fun i => u (idx i)) (l := fun i => l (idx i)) left right
  have name := g.tagGrid size (base.comp (ht.pull idx)) height start ka (d := fun _ => 0)
    (PT.const base.input _) ha (fun _ => Nat.zero_le _)
  exact (ka.countNat.decNatLe height.countNat).truth.impBit (name.sameGrid origin)

end IntervalSums.Machine
