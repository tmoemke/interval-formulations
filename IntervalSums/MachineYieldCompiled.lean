/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldRoom
public import IntervalSums.MachineYieldRecord
public import IntervalSums.MachineSinglePhysical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling a record at the full resolution of one distance -/
namespace IntervalSums.Machine.Yield
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram TurnRead.Physical.Direct Single Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n H D k m M h : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
    {G : (i : ι) → Site (n i) (H i) (m i)}
    {t : (i : ι) → Fin (n i+1)}

local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Upper.NamedKey.GridFit Anchor.Subdivision Comparison.Pivot.Band
variable {d d₀ : (i : ι) → Fin (Full.cap (m i))} {H₀ : ι → Upper.PhysicalHeader}
    {c : ι → Slice.Rational.Cell} {T : ι → ℕ → ℚ} {s v : (i : ι) → Span (n i)}
    {seed : (i : ι) → Comparison.Seed (Upper.U (M i) (d i).val) (pos_U (M i) (d i).val)}
    {f L : ι → ℕ} {small : Bool}

set_option quotPrecheck false
local notation "stage" => fun i : ι => (GramLP.seeds (Upper.U (M i) (d i).val) (pos_U (M i) (d i).val)).code

theorem compiled {e : (i : ι) → Origin.RawColumns (d i) (M i) ⟨L i,f i,(c i).real⟩}
    (hk : PT R x (fun i => ticks (k i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (hd : PT R x (fun i => ticks (d i).val))
    (hL : PT R x (fun i => ticks (L i))) (hf : PT R x (fun i => ticks (f i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hT : Coordinates R x T)
    (hs : PT R x (fun i => (stage) i (seed i))) (he : PT R x (fun i => rawKey (e i)))
    (hr : Room R m M small) (hb : Bound R (fun i => 2^(f i+1))) :
    Single.Ready R x (label) (fun i => Raw.compiled (T i) (t i) (h i) 0 0
      (d i) (M i) (L i) (f i) (c i) (seed i) (e i)) := by
  have ha := tick_sub hm (Catalog.half_pt hd)
  have hD := GramLP.d_pt hM hd
  have hU := GramLP.u_pt hM hd
  have g := hr.top d
  unfold rawKey at he
  apply Single.Ready.byOption he.left
  · intro κ ix eq
    simp only [Raw.compiled,eq]
    exact Single.Ready.fixed (PT.const (hk.input.pull ix) (ratField 0))
  intro κ ix u eu hu
  apply Single.Ready.byOption (he.right.pull ix)
  · intro κ' j ev
    simp only [Raw.compiled,eu,ev]
    exact Single.Ready.fixed (PT.const (hk.input.pull (ix ∘ j)) (ratField 0))
  intro κ' j w ew hw
  simp only [Raw.compiled,eu,ew]
  let q := ix ∘ j
  have hl := PT.const (hk.input.pull q) (ticks 0)
  have ho := PT.const (hk.input.pull q) (field 0)
  apply Single.Ready.both
  · exact Single.Ready.panel (hk.pull q) (ht.pull q) (hh.pull q) hl ho
      (hT.move q (PT.id hl.input)) (ha.pull q) (hD.pull q) (hL.pull q) (hf.pull q) (hc.pull q)
      (hu.pull j) (g.pivots.pull q) (hb.pull q)
  · exact Single.Ready.transcript (hk.pull q) (ht.pull q) (hh.pull q) hl ho
      (hT.move q (PT.id hl.input)) (ha.pull q) (hD.pull q) (hL.pull q) (hf.pull q)
      (hU.pull q) (hc.pull q) hw (hs.pull q) (g.pivots.pull q) (hb.pull q)
      (Single.row_bound (a := fun i => m (q i) - (d (q i)).val/2)
        (D := fun i => Upper.D (M (q i)) (d (q i)).val)
        (s := fun i => 2^(m (q i)-(d (q i)).val/2)) (b := fun _ => 0)
        (U := fun i => Upper.U (M (q i)) (d (q i)).val) (d := L ∘ q) (f := f ∘ q)
        (c := c ∘ q) (u := w) (fun _ _ => by simp) (g.walk.pull q))

end
end IntervalSums.Machine.Yield
