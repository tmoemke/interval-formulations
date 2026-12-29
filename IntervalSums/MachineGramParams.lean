/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleLogic
public import IntervalSums.MachineCatalogRows
public import IntervalSums.GramParameters
public import IntervalSums.SourceSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing the scalar LP construction on tape

Zero encodes the maximum norm. For finite powers the input is the
actual rational exponent. The machine takes the ceiling before
comparing with the length threshold. Only the smaller order is
converted to a unary count.
-/
namespace IntervalSums.Machine.GramLP
open Signed.Gram.Parameters Upper.NamedKey.GridFit Words.Dimensions

def exponent : Power → ℚ
  | .one => 1
  | .finite u _ => u
  | .infty => 0

variable {ι : Type} {R n m : ι → ℕ} {x : ι → Tape} {Q : ι → ℚ} {p : ι → Power}

theorem dyadic_pt (h : PT R x (fun i => ratField (Q i))) :
    PT R x (fun i => ticks (Enumerate.dyadic (Q i))) :=
  h.ceilRat.tickClog

theorem depth_pt (a : ℕ) (h : PT R x (fun i => ratField (Q i))) :
    PT R x (fun i => ticks (depth a (Q i))) :=
  tick_add (a := fun _ => a) (PT.const h.input _) (dyadic_pt h)

theorem memory_pt (h : PT R x (fun i => ticks (m i))) :
    PT R x (fun i => ticks (Size.memory (m i))) :=
  tick_add h (Catalog.cap_pt h)

theorem limit_pt (hn : PT R x (fun i => field (n i))) (h : PT R x (fun i => ratField (Q i))) :
    PT R x (fun i => ticks (Enumerate.dyadic (1+n i/Q i))) :=
  dyadic_pt ((PT.const h.input (ratField 1)).addRat (hn.natRat.divRat h))

theorem order_pt (hp : PT R x (fun i => ratField (exponent (p i))))
    (hn : PT R x (fun i => field (n i))) (h : PT R x (fun i => ratField (Q i))) :
    PT R x (fun i => ticks (order (p i) (n i) (Q i))) := by
  have l := limit_pt hn h
  have a := (hp.eqRat (b := fun _ => 0) (PT.const hp.input _)).ite l.countNat
    (hp.ceilRat.minNat l.countNat)
  have g0 := a.eq (z := fun i => field (if exponent (p i) = 0 then Enumerate.dyadic (1+n i/Q i) else min ⌈exponent (p i)⌉₊ (Enumerate.dyadic (1+n i/Q i)))) (by intro i; by_cases hz : exponent (p i) = 0 <;> simp [hz])
  have f := (PT.const h.input (field 2)).maxNat g0
  have g : PT R x (fun i => field (order (p i) (n i) (Q i))) := by
    apply f.eq
    intro i
    cases p i with
    | one => simp [exponent,order]
    | infty => simp [exponent,order]
    | finite b hb => simp [exponent,order,show b ≠ 0 by linarith]
  apply g.ticksNat
  apply (l.count_bound.inc 2).mono
  intro i
  cases p i <;> simp only [order] <;> omega

theorem local_pt (hp : PT R x (fun i => ratField (exponent (p i))))
    (hn : PT R x (fun i => field (n i))) (h : PT R x (fun i => ratField (Q i))) :
    PT R x (fun i => [useLocal (p i) (n i) (Q i)]) := by
  have o := (order_pt hp hn h).countNat.natRat
  exact ((o.mulRat o).leRat h).eq (by intro i; simp only [useLocal,pow_two])

theorem mass_pt (hp : PT R x (fun i => ratField (exponent (p i))))
    (hn : PT R x (fun i => field (n i))) (h : PT R x (fun i => ratField (Q i))) :
    PT R x (fun i => [useMass (p i) (n i) (Q i)]) := by
  have t := (PT.const h.input (ratField 2)).powRat (order_pt hp hn h)
  exact t.ltRat (hn.natRat.divRat h)

end IntervalSums.Machine.GramLP
