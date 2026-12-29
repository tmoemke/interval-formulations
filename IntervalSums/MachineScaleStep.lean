/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleLive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying one split and the rules of the scalar grammar

The relay checks are run only for requests with positive remaining fuel.
This condition is used to prove that the two child reads remain in bounds.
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

theorem PT.checkTask (p : Fin 96) (t : Fin 3)
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (he : PT R x (fun i => ticks (e i))) (hl : PT R x (fun i => ticks (l i)))
    (hj : PT R x (fun i => ticks (j i))) (hu : PT R x (fun i => ticks (u i)))
    (hx : PT R x (fun i => Catalog.opt Catalog.tag (left i)))
    (hy : PT R x (fun i => Catalog.opt Catalog.tag (right i)))
    (hk : PT R x (fun i => ticks (k i))) (hd : PT R x (fun i => ticks (d i)))
    (hk' : ∀ i, k i < Full.cap (m i)) (hd' : ∀ i, d i ≤ k i + (m i - k i/2)) :
    TestsPT R x (fun i =>
      let g := task (P i) (L i) (w i) (tag i) (e i+1) (l i) (k i) (d i) p t
      g.localTest (e i) (l i) (j i) (u i) ∧ (0 < g.fuel →
        relay (P i) (L i) (w i) (e i) (l i) (j i) (k i) (d i) p t (g.down (e i) 0) (left i) ∧
        relay (P i) (L i) (w i) (e i) (j i) (u i) (k i) (d i) p t (g.down (e i) 1) (right i))) := by
  have g := PT.tagTask p t P L w l ht hm he.tickNext hk hd hk' hd'
  have a := h.tagRead hn hm ht he.tickNext hl hk hd hk' hd' hl
  have b := h.tagRead hn hm ht he.tickNext hl hk hd hk' hd' hj
  have c := h.tagRead hn hm ht he.tickNext hl hk hd hk' hd' hu
  have here := g.checkLocal (l := l) (j := j) (u := u) he a b c
  apply here.andBit
  have info := g
  unfold ScalePT.packet at info
  have need := (PT.const h.input (field 0) : PT R x (fun _ => field 0)).ltNat info.left
  apply need.truth.whenBit
  intro κ ix good
  have next (v : κ) : d (ix v)+1 ≤ k (ix v) + (m (ix v)-k (ix v)/2) := by
    have hg : 0 < k (ix v) + (m (ix v)-k (ix v)/2) - d (ix v) := good v
    omega
  have xok := PT.checkRelay p t 0 (h.pull ix) (hn.pull ix) (hm.pull ix) (ht.pull ix)
    (he.pull ix) (hl.pull ix) (hl.pull ix) (j ∘ ix) (hk.pull ix) (hd.pull ix)
    (fun v => hk' (ix v)) (fun v => hd' (ix v)) next (hx.pull ix)
  have yok := PT.checkRelay p t 1 (h.pull ix) (hn.pull ix) (hm.pull ix) (ht.pull ix)
    (he.pull ix) (hl.pull ix) (hj.pull ix) (u ∘ ix) (hk.pull ix) (hd.pull ix)
    (fun v => hk' (ix v)) (fun v => hd' (ix v)) next (hy.pull ix)
  exact xok.andBit yok

theorem PT.checkStep (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (he : PT R x (fun i => ticks (e i))) (hl : PT R x (fun i => ticks (l i)))
    (hj : PT R x (fun i => ticks (j i))) (hu : PT R x (fun i => ticks (u i)))
    (hx : PT R x (fun i => Catalog.opt Catalog.tag (left i)))
    (hy : PT R x (fun i => Catalog.opt Catalog.tag (right i))) :
    TestsPT R x (fun i => step (P i) (L i) (w i) (e i) (l i) (j i) (u i)
      (tag i) (left i) (right i)) := by
  unfold step
  apply (h.checkOpen hn hm ht he.tickNext hl hu).andBit
  apply (PT.checkUpdate false hm ht hx).andBit
  apply (PT.checkUpdate true hm ht hy).andBit
  apply hm.checkLive he.tickNext
  intro κ ix a b p t y base ka db ha hb
  exact PT.checkTask p t (base.comp (h.pull ix)) (base.comp (hn.pull ix))
    (base.comp (hm.pull ix)) (base.comp (ht.pull ix)) (base.comp (he.pull ix))
    (base.comp (hl.pull ix)) (base.comp (hj.pull ix)) (base.comp (hu.pull ix))
    (base.comp (hx.pull ix)) (base.comp (hy.pull ix)) ka db ha hb

theorem PT.checkLeaf (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (hl : PT R x (fun i => ticks (l i))) (hu : PT R x (fun i => ticks (u i))) :
    TestsPT R x (fun i => (rules (P i) (L i) (w i) (m i)).leaf (l i) (u i) (tag i)) := by
  have zero : PT R x (fun _ => ticks 0) := PT.const h.input _
  exact (h.checkOpen hn hm ht zero hl hu).andBit (h.checkCorrect hn hm ht zero hl hu)

theorem PT.checkNode (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (he : PT R x (fun i => ticks (e i))) (hl : PT R x (fun i => ticks (l i)))
    (hj : PT R x (fun i => ticks (j i))) (hu : PT R x (fun i => ticks (u i)))
    (hx : PT R x (fun i => Catalog.opt Catalog.tag (left i)))
    (hy : PT R x (fun i => Catalog.opt Catalog.tag (right i))) :
    TestsPT R x (fun i => (rules (P i) (L i) (w i) (m i)).node (e i) (l i) (j i) (u i)
      (tag i) (left i) (right i)) :=
  h.checkStep hn hm ht (tick_sub he (b := fun _ => 1) (PT.const he.input _)) hl hj hu hx hy

theorem PT.checkRoot
    (P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i))
    (L : (i : ι) → Levels (I i) (H i)) (w : (i : ι) → Z i → ℝ)
    (ht : PT R x (fun i => Catalog.tag (tag i))) :
    TestsPT R x (fun i => (rules (P i) (L i) (w i) (m i)).root (tag i)) := by
  have z := ht.tagTurns.countNat.decNatEq (m := fun _ => 0) (PT.const ht.input _)
  apply z.truth.iffBit
  intro i
  simp only [rules,Fin.ext_iff,Turns.memory,Nat.zero_mod]

end IntervalSums.Machine
