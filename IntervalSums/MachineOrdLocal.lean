/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The five ordinary rule tests

Each successful shape has its own control. The real split comparison
is exactly the rational comparison of Enumerate.gap_iff.
-/
namespace IntervalSums.Machine
open Catalog Ordinary

variable {ι : Type} {R n H D : ι → ℕ} {x y : ι → Tape}
    {A S : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → State (n i) (H i) (D i) (S i)}
    {m : (i : ι) → Move (n i) (A i)}
    {b : (i : ι) → Flow.Branch (S i)}
open Enumerate (Input)
open OrdPT ScalePT

variable {I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {d : ι → ℚ}
    {ss : (i : ι) → Input (S i)} {as : (i : ι) → Input (A i)}
    {j : (i : ι) → Fin (n i)} {a : (i : ι) → A i}
    {v u : (i : ι) → State (n i) (H i) (D i) (S i)}

theorem PT.ordGap {a b k : ι → ℕ} (hd : PT R x (fun i => ratField (d i)))
    (hb : PT R x (fun i => field (b i))) (ha : PT R x (fun i => field (a i)))
    (hk : PT R x (fun i => field (k i))) :
    TestsPT R x (fun i => Enumerate.gap (d i) (b i) (a i) (k i)) := by
  have one : PT R x (fun _ => field 1) := PT.const hd.input _
  have one' : PT R x (fun _ => ratField 1) := PT.const hd.input _
  have low := (((one.addNat hb).addNat ha).decNatLe hk).truth
  have high := (hk.natRat.leRat ((one'.addRat hd).mulRat
    ((one'.addRat hb.natRat).addRat ha.natRat))).truth
  exact low.andBit high

theorem PT.ordStop (P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i))
    (X : (i : ι) → Fin (n i) → A i → ℕ) (d : ι → ℚ)
    (he : ∀ i, Function.Injective (e i))
    (hs : PT R x (fun i => state (e i) (s i))) :
    TestsPT R x (fun i => Enumerate.allowed (P i) (X i) (d i) (s i) .stop .leaf) := by
  classical
  have z : PT R x (fun _ => field 0) := PT.const hs.input _
  exact (hs.ordLevel.countNat.decNatEq z).truth.andBit
    ((hs.ordLo.finEq hs.ordHi).truth.andBit
      ((hs.ordFirst.stateEq hs.ordLast he).truth.andBit (hs.ordBoundary z z).truth))

theorem PT.ordLift (P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i))
    (X : (i : ι) → Fin (n i) → A i → ℕ) (d : ι → ℚ)
    (he : ∀ i, Function.Injective (e i))
    (hs : PT R x (fun i => state (e i) (s i)))
    (hv : PT R x (fun i => state (e i) (v i)))
    (hD : PT R x (fun i => field (D i))) :
    TestsPT R x (fun i => Enumerate.allowed (P i) (X i) (d i) (s i) .left (.unary (v i))) ∧
    TestsPT R x (fun i => Enumerate.allowed (P i) (X i) (d i) (s i) .right (.unary (v i))) := by
  classical
  have one : PT R x (fun _ => field 1) := PT.const hs.input _
  have level := (hs.ordLevel.countNat.decNatEq (hv.ordLevel.countNat.addNat one)).truth
  have lo := (hv.ordLo.finEq hs.ordLo).truth
  have hi := (hv.ordHi.finEq hs.ordHi).truth
  have fst := (hv.ordFirst.stateEq hs.ordFirst he).truth
  have snd := (hv.ordLast.stateEq hs.ordLast he).truth
  have l := (hs.ordBoundary hv.ordLeft (hv.ordRight.shifted hv.ordLevel hD)).truth
  have r := (hs.ordBoundary (hv.ordLeft.shifted hv.ordLevel hD) hv.ordRight).truth
  exact ⟨level.andBit (lo.andBit (hi.andBit (fst.andBit (snd.andBit l)))),
    level.andBit (lo.andBit (hi.andBit (fst.andBit (snd.andBit r))))⟩

theorem PT.ordNext (h : PT R x (fun i => ticks (j i).val)) :
    PT R x (fun i => ticks (j i).succ.val) :=
  (h.append (PT.const h.input (ticks 1))).eq (fun _ => ticks_append _ _)

theorem PT.ordStep (d : ι → ℚ)
    (he : ∀ i, Function.Injective (e i)) (hf : ∀ i, Function.Injective (f i))
    (ht : PT R x (fun i => transitions (P i) (e i) (f i) (ss i) (as i)))
    (hx : PT R x (fun i => increments (X i) (f i) (as i)))
    (hs : PT R x (fun i => state (e i) (s i)))
    (hv : PT R x (fun i => state (e i) (v i)))
    (hj : PT R x (fun i => ticks (j i).val)) (ha : PT R x (fun i => f i (a i))) :
    TestsPT R x (fun i => Enumerate.allowed (P i) (X i) (d i) (s i)
      (.take (j i) (a i)) (.unary (v i))) := by
  classical
  have z : PT R x (fun _ => field 0) := PT.const hs.input _
  have level := (hs.ordLevel.countNat.decNatEq z).truth
  have lo := (hs.ordLo.finEq (b := fun i => (j i).castSucc) hj).truth
  have inside := (hj.countNat.ltNat hs.ordHi.countNat).truth
  have gap := (hs.ordBoundary z z).truth
  have level' := (hv.ordLevel.countNat.decNatEq z).truth
  have lo' := (hv.ordLo.finEq (b := fun i => (j i).succ) hj.ordNext).truth
  have hi := (hv.ordHi.finEq hs.ordHi).truth
  have snd := (hv.ordLast.stateEq hs.ordLast he).truth
  have arc := ht.ordTransition he hf hj ha hs.ordFirst hv.ordFirst
  have zero := ((hx.ordIncrement hf hj ha).decNatEq z).truth
  exact level.andBit (lo.andBit (inside.andBit (gap.andBit
      (level'.andBit (lo'.andBit (hi.andBit (snd.andBit (arc.andBit zero))))))))

theorem PT.ordSplit
    (he : ∀ i, Function.Injective (e i)) (hf : ∀ i, Function.Injective (f i))
    (ht : PT R x (fun i => transitions (P i) (e i) (f i) (ss i) (as i)))
    (hx : PT R x (fun i => increments (X i) (f i) (as i)))
    (hd : PT R x (fun i => ratField (d i)))
    (hs : PT R x (fun i => state (e i) (s i)))
    (hv : PT R x (fun i => state (e i) (v i)))
    (hu : PT R x (fun i => state (e i) (u i)))
    (hj : PT R x (fun i => ticks (j i).val)) (ha : PT R x (fun i => f i (a i))) :
    TestsPT R x (fun i => Enumerate.allowed (P i) (X i) (d i) (s i)
      (.take (j i) (a i)) (.split (v i) (u i))) := by
  classical
  have one : PT R x (fun _ => field 1) := PT.const hs.input _
  have level := (hs.ordLevel.countNat.decNatEq (hv.ordLevel.countNat.addNat one)).truth
  have level' := (hu.ordLevel.countNat.decNatEq hv.ordLevel.countNat).truth
  have lo := (hv.ordLo.finEq hs.ordLo).truth
  have hi := (hu.ordHi.finEq hs.ordHi).truth
  have right := (hv.ordHi.finEq (b := fun i => (j i).castSucc) hj).truth
  have left := (hu.ordLo.finEq (b := fun i => (j i).succ) hj.ordNext).truth
  have fst := (hv.ordFirst.stateEq hs.ordFirst he).truth
  have snd := (hu.ordLast.stateEq hs.ordLast he).truth
  have arc := ht.ordTransition he hf hj ha hv.ordLast hu.ordFirst
  have ok := hd.ordGap hv.ordRight hu.ordLeft (hx.ordIncrement hf hj ha)
  have bd := (hs.ordBoundary hv.ordLeft hu.ordRight).truth
  exact level.andBit (level'.andBit (lo.andBit (hi.andBit (right.andBit (left.andBit
      (fst.andBit (snd.andBit (arc.andBit (ok.andBit bd)))))))))

end IntervalSums.Machine
