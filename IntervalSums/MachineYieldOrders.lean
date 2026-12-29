/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldRoom
public import IntervalSums.MachineYieldRecord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating records from implicit headers -/
namespace IntervalSums.Machine.Yield
open Signed.Gram TurnRead.Physical.Direct Upper Upper.NamedKey.GridFit
open Anchor.Subdivision Comparison.Pivot.Band Single ReaderData

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n m M f L : ι → ℕ} {x : ι → Tape}
    {d d₀ : (i : ι) → Fin (Full.cap (m i))} {H₀ : ι → PhysicalHeader}
    {c : ι → Slice.Rational.Cell} {T : ι → ℕ → ℚ} {s v : (i : ι) → Span (n i)}

open Enumerate (Input)
open Words.Threshold

structure Rows where
  order (c : Slice.Rational.Cell) (a D L f U : ℕ) (hD : 0 < D) :
    Input (Slice.Row a D L f c.real (2^a) 0 U)
  print {ι : Type} {R a D L f U : ι → ℕ} {x : ι → Tape} {c : ι → Slice.Rational.Cell}
    (hc : PT R x (fun i => Cells.code (c i))) (ha : PT R x (fun i => ticks (a i)))
    (hD : PT R x (fun i => ticks (D i))) (hL : PT R x (fun i => ticks (L i)))
    (hf : PT R x (fun i => ticks (f i))) (hU : PT R x (fun i => ticks (U i)))
    (hr : Physical.Room R a D (fun i => 2^a i) (fun _ => 0) U) (hp : ∀ i, 0 < D i)
    (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table Physical.row (order (c i) (a i) (D i) (L i) (f i) (U i) (hp i)).data)

abbrev root {n m : ℕ} (T : ℕ → ℚ) (s v : Span n) (d : Fin (Full.cap m)) (M : ℕ) :=
  Raw.computedHeader T s.1.val (s.2.val+1) v.1.val (v.2.val+1) d M

namespace Rows

variable (g : Rows)

section
variable {n m M : ℕ} {d d₀ : Fin (Full.cap m)} {H₀ : PhysicalHeader}
    {T : ℕ → ℚ} {s v : Span n}

def rawFixed (d : Fin (Full.cap m)) (M L f : ℕ) (c : Slice.Rational.Cell) :
    Input (Origin.RawColumns d M ⟨L,f,c.real⟩) :=
  prodOrder (optOrder (Physical.markings (m-d.val/2) (D M d.val) L f))
    (optOrder (g.order c (m-d.val/2) (D M d.val) L f (U M d.val) (by unfold D; omega)))

def shortFixed (n : ℕ) (d : Fin (Full.cap m)) (M L f : ℕ) (c : Slice.Rational.Cell) :
    Input (Origin.SmallRaw n d M ⟨L,f,c.real⟩) :=
  prodOrder (optOrder (Physical.smalls (m-d.val/2) (D M d.val) f (n+2)))
    (optOrder (g.order c (m-d.val/2) (D M d.val) L f (U M d.val) (by unfold D; omega)))

def rawOrder (a : d = d₀) (b : root T s v d M = H₀) : Input (Origin.RawColumns d₀ M H₀) := by
  subst d₀ H₀
  let f := Raw.rootDepth T s.1.val (s.2.val+1) v.1.val (v.2.val+1)
  exact g.rawFixed d M (Anchor.localBits (D M d.val)) f (Raw.rootCell (T s.1.val) f)

def shortOrder (b : root T s v d M = H₀) : Input (Origin.SmallRaw n d M H₀) := by
  subst H₀
  let f := Raw.rootDepth T s.1.val (s.2.val+1) v.1.val (v.2.val+1)
  exact g.shortFixed n d M (Anchor.localBits (D M d.val)) f (Raw.rootCell (T s.1.val) f)

theorem rawOrder_eq (a : d = d₀) (b : root T s v d M = H₀) :
    table rawKey (g.rawFixed d M (Anchor.localBits (D M d.val)) (Literal.depth T s v)
      (Raw.rootCell (T s.1.val) (Literal.depth T s v))).data =
      table rawKey (g.rawOrder a b).data := by subst d₀ H₀; rfl

theorem shortOrder_eq (b : root T s v d M = H₀) :
    table shortKey (g.shortFixed n d M (Anchor.localBits (D M d.val)) (Literal.depth T s v)
      (Raw.rootCell (T s.1.val) (Literal.depth T s v))).data =
      table shortKey (g.shortOrder b).data := by subst H₀; rfl
end

theorem raw_fixed_pt
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hd : PT R x (fun i => ticks (d i).val)) (hL : PT R x (fun i => ticks (L i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hr : Room R m M false) (hb : Bound R (fun i => 2^(f i+1))) (hv : Bound R (fun i => 2^(L i))) :
    PT R x (fun i => table rawKey (g.rawFixed (d i) (M i) (L i) (f i) (c i)).data) := by
  have ha := tick_sub hm (Catalog.half_pt hd)
  have hD := GramLP.d_pt hM hd
  have top := hr.top d
  have e := Physical.markings_pt ha hD hL hf top.full hb hv
  have r := g.print hc ha hD hL hf (GramLP.u_pt hM hd) top (fun _ => by unfold D; omega) hb
  exact e.optionRows.depProduct r.optionRows

theorem short_fixed_pt (hn : PT R x (fun i => ticks (n i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hd : PT R x (fun i => ticks (d i).val)) (hL : PT R x (fun i => ticks (L i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hr : Room R m M true) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table shortKey (g.shortFixed (n i) (d i) (M i) (L i) (f i) (c i)).data) := by
  have ha := tick_sub hm (Catalog.half_pt hd)
  have hD := GramLP.d_pt hM hd
  have top := hr.top d
  have e := Physical.smalls_pt ha hD hf (succ (succ hn)) top.full hb
  have r := g.print hc ha hD hL hf (GramLP.u_pt hM hd) top (fun _ => by unfold D; omega) hb
  exact e.optionRows.depProduct r.optionRows

theorem raw_pt (a : ∀ i, d i = d₀ i) (b : ∀ i, root (T i) (s i) (v i) (d i) (M i) = H₀ i)
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hd : PT R x (fun i => ticks (d i).val)) (ht : Coordinates R x T)
    (hs : PT R x (fun i => span (s i))) (hv : PT R x (fun i => span (v i)))
    (hr : Room R m M false) (hb : Bound R (fun i => 2^(Literal.depth (T i) (s i) (v i)+1))) :
    PT R x (fun i => table rawKey (g.rawOrder (a i) (b i)).data) := by
  have hf := ht.levels hs hv
  have hc := ht.root hs.left hf
  have u := g.raw_fixed_pt hm hM hd (Gate.localBits_pt (GramLP.d_pt hM hd))
    hf hc hr hb (hr.raw rfl id d)
  exact u.eq fun i => g.rawOrder_eq (a i) (b i)

theorem short_pt (b : ∀ i, root (T i) (s i) (v i) (d i) (M i) = H₀ i)
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (hd : PT R x (fun i => ticks (d i).val))
    (ht : Coordinates R x T) (hs : PT R x (fun i => span (s i)))
    (hv : PT R x (fun i => span (v i))) (hr : Room R m M true)
    (hb : Bound R (fun i => 2^(Literal.depth (T i) (s i) (v i)+1))) :
    PT R x (fun i => table shortKey (g.shortOrder (b i)).data) := by
  have hf := ht.levels hs hv
  have hc := ht.root hs.left hf
  have u := g.short_fixed_pt hn hm hM hd (Gate.localBits_pt (GramLP.d_pt hM hd))
    hf hc hr hb
  exact u.eq fun i => g.shortOrder_eq (b i)

end Rows
end
end IntervalSums.Machine.Yield
