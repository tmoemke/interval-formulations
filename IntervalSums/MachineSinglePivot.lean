/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleRoot
public import IntervalSums.MachineSingleBatch
public import IntervalSums.MachineSingleOps
public import IntervalSums.GramRawLabel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Two nested sums of constant-state mark tests -/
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

open Comparison.Pivot.Band Words.Dimensions Words.Threshold
open Upper.NamedKey.GridFit

variable {m M h f l r s u a b v z : ι → ℕ} {t : (i : ι) → Fin (n i+1)}
    {d : (i : ι) → Fin (Full.cap (m i))} {T : ι → ℕ → ℚ}
    {test : ι → Raw.Guess → ℕ → ℕ → ℕ → ℚ}

theorem perfect_pt (ha : PT R x (fun i => ticks (a i))) (hb : Bound R (fun i => 2^a i)) :
    PT R x (fun i => ticks (perfect (a i)).size) :=
  (tick_sub (ha.powTwo.ticksNat hb) (b := fun _ => 1) (PT.const ha.input _)).eq
    (by intro i; simp only [perfect_size])

theorem spot (ha : PT R x (fun i => ticks (a i))) (hb : PT R x (fun i => ticks (b i))) :
    PT R x (fun i => ratField (if a i = b i then 1 else 0)) :=
  (ha.countNat.decNatEq hb.countNat).decRat
    (PT.const ha.input (ratField 1)) (PT.const ha.input (ratField 0))

theorem Prepared.pivot (hk : PT R x (fun i => ticks (k i)))
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (ha : PT R x (fun i => ticks (a i))) (hf : PT R x (fun i => ticks (f i)))
    (hz : PT R x (fun i => ticks (z i)))

    (hpow : Bound R (fun i => 2^(2^a i))) (hdepth : Bound R (fun i => 2^(f i + 1)))
    (g : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape)
      (w : (i : κ) → Guess.OptionAt (perfect (a (ix i))).size (f (ix i))) (b j v : κ → ℕ),
      (∀ i, b i < (perfect (a (ix i))).size) → (∀ i, j i < (perfect (a (ix i))).size) →
      PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun i => Guess.key (perfect (a (ix i))).size (f (ix i)) (w i)) →
      PT (R ∘ ix) y (fun i => ticks (b i)) → PT (R ∘ ix) y (fun i => ticks (j i)) →
      PT (R ∘ ix) y (fun i => ticks (v i)) →
      PT (R ∘ ix) y (fun i => ratField (test (ix i) (w i).val (b i) (j i) (v i)))) :
    Prepared R x (label) (fun i => Raw.machine (t i) (h i) (a i) (f i)
      (fun j => if j = z i then 1 else 0) (test i)) := by
  let N := fun i => (perfect (a i)).size
  have hn := perfect_pt ha (hpow.mono (fun _ => Nat.lt_two_pow_self.le))
  have hs : PT R x (fun i => table Catalog.fin (finOrder (N i)).data) := hn.finRows
  have hw := Guess.choices_pt hn hf (hpow.mono (by
    intro i
    rw [perfect_size]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) hdepth
  unfold Raw.machine
  apply Prepared.plus (Prepared.constant (spot (a := fun _ => 0) (PT.const ha.input _) hz))

  apply Prepared.sumOf hs (fun _ => Catalog.fin_inj)
  apply Family.intro hs
  intro κ ix y b hy hb
  unfold Catalog.fin at hb
  have z' := hy.comp (hz.pull ix)
  apply Prepared.scale _ ((spot (tick_add hb (b := fun _ => 1) (PT.const hb.input _)) z').subRat
    (spot hb z'))
  have hw' := hy.comp (hw.pull ix)
  apply Prepared.sumOf hw' (fun _ => Guess.key_inj _ _)
  apply Family.intro hw'
  intro κ' j y' w hy' hw''
  let r := ix ∘ j
  have old := hy'.comp (hy.pull j)
  apply Prepared.markBatch (old.comp (hk.pull r)) (old.comp (ht.pull r)) (old.comp (hh.pull r))
    (old.comp (ha.pull r)) (old.comp (hn.pull r))
  · intro _ _ _ _ _ _ hj
    exact (tick_add hj (b := fun _ => 1) (PT.const hj.input _)).countNat
  intro κ'' l y'' j' v hj' hy'' hj hv
  exact g (r ∘ l) y'' (fun i => w (l i)) (fun i => (b (j (l i))).val) j' v
    (fun _ => Fin.isLt _) hj' (hy''.comp (old.pull l)) (hy''.comp (hw''.pull l))
    (hy''.comp ((hy'.comp (hb.pull j)).pull l)) hj hv

end IntervalSums.Machine.Single
