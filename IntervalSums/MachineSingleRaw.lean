/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePivot
public import IntervalSums.GramOutputSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling a raw count at a tag -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Words.Dimensions Words.Threshold Upper.NamedKey.GridFit
open TurnRead.Physical.Direct

variable {m M h l f z : ι → ℕ} {t u : (i : ι) → Fin (n i+1)}
    {s v : (i : ι) → Span (n i)} {d : (i : ι) → Fin (Full.cap (m i))}
    {T : ι → ℕ → ℚ} {q : (i : ι) → Fin (2^Full.cap (m i))}

abbrev span {n : ℕ} : Span n → Tape := pairKey Catalog.fin Catalog.fin

theorem upperD (hM : PT R x (fun i => field (M i))) (hd : PT R x (fun i => ticks (d i).val)) :
    PT R x (fun i => field (Upper.D (M i) (d i).val)) :=
  (hM.addNat hd.countNat).addNat (PT.const hd.input (field 6))

theorem succ {j : ι → ℕ} (hj : PT R x (fun i => ticks (j i))) :
    PT R x (fun i => ticks (j i+1)) :=
  tick_add hj (b := fun _ => 1) (PT.const hj.input _)

theorem Coordinates.levels (ht : Coordinates R x T) (hs : PT R x (fun i => span (s i)))
    (hv : PT R x (fun i => span (v i))) :
    PT R x (fun i => ticks (Literal.depth (T i) (s i) (v i))) := by
  unfold span pairKey Catalog.fin at hs hv
  exact ht.depth hs.left (succ hs.right) hv.left (succ hv.right)

theorem depth_bound [∀ i, Fintype (I i)] (E : (i : ι) → Upper.NamedKey.ExpandedPositions.Heights (n i) (I i) (H i))
    (ht : ∀ i j, (T i j : ℝ) = (E i).T (h i) j) (hn : ∀ i, 0 < n i) (hb : Bound R n) :
    Bound R (fun i => 2^(Literal.depth (T i) (s i) (v i)+1)) := by
  refine ((hb.scale 10).mul (Bound.const R 2)).mono ?_
  intro i
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (Raw.rootWidth_le (E i) (h i) (T i) (ht i) (hn i) _ _ _ _
    (Nat.succ_le_succ (Nat.le_of_lt_succ (s i).2.isLt))
    (Nat.succ_le_succ (Nat.le_of_lt_succ (v i).2.isLt)))

theorem Ready.rawTest (hk : PT R x (fun i => ticks (k i)))
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hT : Coordinates R x T) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => field (M i))) (hd : PT R x (fun i => ticks (d i).val))
    (hs : PT R x (fun i => span (s i))) (hv : PT R x (fun i => span (v i)))
    (hz : PT R x (fun i => ticks (z i))) (hb : Bound R (fun i => 2^(2^m i)))
    (hc : Bound R (fun i => 2^(Literal.depth (T i) (s i) (v i)+1))) :
    Ready R x (label) (fun i => Literal.rawTest (t i) (h i) (T i) (M i) (d i) (s i) (v i)
      (z i)) := by

  have ha := tick_sub hm (Catalog.half_pt hd)
  have hf := hT.levels hs hv
  have he := upperD hM hd
  unfold span pairKey Catalog.fin at hs
  have hroot := hT.root hs.left hf
  have hw := hT.read ht
  apply Prepared.pivot (P := P) (X := X) (δ := δ) (H := H) (D := D) (sk := sk) (ak := ak)
    (test := fun i => Raw.rationalGate (T i) (s i).1.val ((s i).2.val+1)
      (v i).1.val ((v i).2.val+1) (d i) (M i) (t i).val)
    hk ht hh ha hf hz
    (hb.mono (fun _ => Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))) hc
  intro κ ix y w b j r hbi hji hy hp h₁ h₂ h₃
  have f' := hy.comp (hf.pull ix)
  exact Cells.chosen_pt hp (hy.comp (he.pull ix)) (hy.comp (ha.pull ix)) f'
    (Cells.two_pt f') (hy.comp (hroot.pull ix)) (hy.comp (hw.pull ix))
    h₁ h₂ (hT ix _ r hy h₃) hbi hji (hc.pull ix)

end IntervalSums.Machine.Single
