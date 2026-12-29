/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPNeighbor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Tests on both arms of an upward crossing -/
namespace IntervalSums.Machine.Gate
open Single
open Flow.TreeGram.Automaton
open Signed.Gram

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K m M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

variable {t : (i : ι) → Fin (n i+1)} {h : ι → ℕ}
    {missing right : ι → Bool} {p q : ι → ℕ → ℕ → Bool}

variable {L U : (i : ι) → Fin (n i+1)} {a : ι → ℕ}

theorem leftArm (r : Bool)
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (ha : PT R x (fun i => ticks (a i))) (hp : Range R x p) :
    Prepared R x (label) (fun i => blockAt id (t i) (h i) (fun l u (v : Fin (2^a i)) =>
      if (decide (v.val + 1 = 2^(a i-1)) = r) ∧ p i l (u+1) then 1 else 0)) := by
  apply Prepared.blockAt ht hh ha
  intro κ ix y l u v hy hl hu hv
  have limit := Words.Threshold.tick_sub (hy.comp (ha.pull ix)) (b := fun _ => 1)
    (PT.const hy.input _)
  have f := (hv.addNat (b := fun _ => 1) (PT.const hv.input _)).decNatEq limit.powTwo
  exact ((PT.fixedMap (e := flag) f flag_inj (fun b => [decide (b = r)])).decAnd
    ((hp.run ix y l _ hy hl hu.nextTicks).eq (fun _ => by simp))).testRat

theorem rightArm (r : Bool)
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (ha : PT R x (fun i => ticks (a i))) (hp : Range R x p) :
    Prepared R x (label) (fun i => blockAt id (t i) (h i) (fun l u (v : Fin (2^a i)) =>
      if (decide (v.val = 2^(a i-1)) = r) ∧ p i l (u+1) then 1 else 0)) := by
  apply Prepared.blockAt ht hh ha
  intro κ ix y l u v hy hl hu hv
  have limit := Words.Threshold.tick_sub (hy.comp (ha.pull ix)) (b := fun _ => 1)
    (PT.const hy.input _)
  have f := hv.decNatEq limit.powTwo
  exact ((PT.fixedMap (e := flag) f flag_inj (fun b => [decide (b = r)])).decAnd
    ((hp.run ix y l _ hy hl hu.nextTicks).eq (fun _ => by simp))).testRat

theorem center (r : Bool)
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hl : PT R x (fun i => ticks (L i).val)) :
    Prepared R x (label) (fun i => blockAt id (t i) (h i) (fun l u (_ : Fin (2^0)) =>
      if decide (l ≤ (L i).val ∧ (L i).val ≤ u) = r then 1 else 0)) := by
  apply Prepared.blockAt ht hh (PT.const ht.input (ticks 0))
  intro κ ix y l u v hy h₁ h₂ hv
  have left := (hy.comp (hl.pull ix)).countNat
  have f := (h₁.countNat.decNatLe left).decAnd (left.decNatLe h₂.countNat)
  exact (PT.fixedMap (e := flag) f flag_inj (fun b => [decide (b = r)])).testRat

theorem crossing
    (hl : PT R x (fun i => ticks (L i).val)) (hu : PT R x (fun i => ticks (U i).val))
    (hh : PT R x (fun i => ticks (h i))) (ha : PT R x (fun i => ticks (a i)))
    (hm : PT R x (fun i => [missing i])) (hp : Range R x p) (hq : Range R x q) :
    Ready R x (label)
      (fun i => Rising.query (L i) (U i) (h i) (a i) (missing i) (p i) (q i)) := by
  unfold Rising.query
  dsimp only
  apply Prepared.plus
  · apply Prepared.tensor
    · exact leftArm true hl hh ha hp
    apply Prepared.tensor
    · exact rightArm true hu hh ha hq
    exact center true hu (Words.Dimensions.tick_add hh ha) hl
  apply Prepared.scale _ hm.boolRat
  apply Prepared.plus
  · exact leftArm false hl hh ha (Range.fixed true)
  apply Prepared.tensor
  · exact leftArm true hl hh ha (Range.fixed true)
  apply Prepared.plus
  · exact rightArm false hu hh ha (Range.fixed true)
  apply Prepared.tensor
  · exact rightArm true hu hh ha (Range.fixed true)
  exact center false hu (Words.Dimensions.tick_add hh ha) hl

end IntervalSums.Machine.Gate
