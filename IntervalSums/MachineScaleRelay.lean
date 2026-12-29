/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleHolds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Relaying a request to an optional child

The presence bit selects a gap check or a packet comparison. The
arithmetic identity for the two height indices is used only to prove
that the threshold functions agree.
-/
namespace IntervalSums.Machine
open Enumerate Packets Protocol Geometry Words.Dimensions Words.Threshold

variable {ι : Type} {R n H e m k d l j u v r : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {tag : (i : ι) → Protocol.Tag (n i) (m i)}
    [∀ i, Fintype (Z i)]
variable {left right : (i : ι) → Option (Protocol.Tag (n i) (m i))}

theorem PT.tickNext (he : PT R x (fun i => ticks (e i))) :
    PT R x (fun i => ticks (e i+1)) :=
  tick_add he (b := fun _ => 1) (PT.const he.input _)

theorem PT.checkUpdate (b : Bool) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (hx : PT R x (fun i => Catalog.opt Catalog.tag (left i))) :
    TestsPT R x (fun i => update (tag i) b (left i)) := by
  apply hx.byOption
  · intro κ ix eq
    exact PT.trueBit (hx.input.pull ix) (fun v => by
      dsimp only [Function.comp_apply]
      rw [eq]; exact trivial)
  · intro κ ix child eq hc
    have two : PT R x (fun _ => field 2) := PT.const hm.input _
    have bit : PT R x (fun _ => field b.toNat) := PT.const hm.input _
    have suffix := ((two.mulNat ht.tagTurns.countNat).addNat bit).modNat
      (tick_mul (a := fun _ => 2) (PT.const hm.input _) hm.scalarCap).powTwo
    apply (hc.tagTurns.countNat.decNatEq (suffix.pull ix)).truth.iffBit
    intro v
    dsimp only [Function.comp_apply]
    rw [eq,update,Fin.ext_iff]
    rfl

theorem PT.checkRelay (p : Fin 96) (t : Fin 3) (side : ℕ)
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (he : PT R x (fun i => ticks (e i))) (hl : PT R x (fun i => ticks (l i)))
    (hj : PT R x (fun i => ticks (j i))) (u : ι → ℕ)
    (hk : PT R x (fun i => ticks (k i))) (hd : PT R x (fun i => ticks (d i)))
    (hk' : ∀ i, k i < Full.cap (m i)) (hd' : ∀ i, d i ≤ k i + (m i - k i/2))
    (next : ∀ i, d i + 1 ≤ k i + (m i - k i/2))
    (hx : PT R x (fun i => Catalog.opt Catalog.tag (left i))) :
    TestsPT R x (fun i => relay (P i) (L i) (w i) (e i) (j i) (u i) (k i) (d i) p t
      ((task (P i) (L i) (w i) (tag i) (e i+1) (l i) (k i) (d i) p t).down (e i) side)
      (left i)) := by
  have g := PT.tagTask p t P L w l ht hm he.tickNext hk hd hk' hd'
  have down := g.packetDown side he
  apply hx.byOption
  · intro κ ix eq
    have read := h.tagRead hn hm ht he.tickNext hl hk hd hk' hd' hj
    have ok := PT.holdsGap (l := j) e u down read
    apply (ok.pull ix).iffBit
    intro v
    dsimp only [Function.comp_apply]
    rw [eq,relay]
  · intro κ ix child eq hc
    have child_packet := PT.tagTask p t (fun v => P (ix v)) (fun v => L (ix v))
      (fun v => w (ix v)) (fun v => j (ix v)) hc (hm.pull ix) (he.pull ix)
      (hk.pull ix) (hd.tickNext.pull ix) (fun v => hk' (ix v)) (fun v => next (ix v))
    have name := h.tagGrid hn ht he.tickNext hl hk hd hk' hd'
    have cn := (h.pull ix).tagGrid (hn.pull ix) hc (he.pull ix) (hj.pull ix)
      (hk.pull ix) (hd.tickNext.pull ix) (fun v => hk' (ix v)) (fun v => next (ix v))
    have names := (name.pull ix).sameGrid cn
    have ok := (down.pull ix).packetMatch child_packet (by
      intro v
      simp only [task,Demand.down,show e (ix v)+1+d (ix v) = e (ix v)+(d (ix v)+1) by omega])
      (names.iffBit (fun v => (D (ix v)).coords.match_grid ..))
    apply ok.iffBit
    intro v
    dsimp only [Function.comp_apply]
    rw [eq,relay]

end IntervalSums.Machine
