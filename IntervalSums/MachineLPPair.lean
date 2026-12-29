/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPNeighbor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The complete adjacent-block test -/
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

variable {side : ι → Option Bool}

theorem point (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hp : Range R x p) :
    Prepared R x (label) (fun i => blockAt id (t i) (h i) (fun l u (_ : Fin (2^0)) =>
      if p i l (u+1) then 1 else 0)) := by
  apply Prepared.blockAt ht hh (PT.const ht.input (ticks 0))
  intro κ ix y l u v hy h₁ h₂ hv
  exact (hp.run ix y l _ hy h₁ h₂.nextTicks).boolRat

theorem Range.and (hp : Range R x p) (hq : Range R x q) :
    Range R x (fun i l u => p i l u && q i l u) :=
  ⟨fun ix y l u hy hl hu => (hp.run ix y l u hy hl hu).boolAnd (hq.run ix y l u hy hl hu)⟩

theorem pair
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hs : PT R x (fun i => Catalog.opt flag (side i)))
    (hm : PT R x (fun i => [missing i])) (hp : Range R x p) (hq : Range R x q) :
    Ready R x (label)
      (fun i => PairRead.testAt (t i) (h i) (side i) (missing i) (p i) (q i)) := by
  have cmp := hh.countNat.decNatLe hH.nextTicks.countNat
  have beyond := (hp.and hq).eval (l := fun _ => 0) (PT.const hn.input _) hn.nextTicks
  apply Ready.byOption hs
  · intro κ ix eq
    simp only [PairRead.testAt,eq,Option.isSome_none,Bool.false_eq_true,if_false]
    apply Ready.choose (cmp.pull ix)
    · exact point (ht.pull ix) (hh.pull ix) ((hp.and hq).pull ix)
    exact Ready.fixed (beyond.pull ix).boolRat
  · intro κ ix b eq hb
    simp only [PairRead.testAt,eq,Option.isSome_some,if_true]
    apply Ready.choose (cmp.pull ix)
    · apply Prepared.plus
      · apply Prepared.tensor
        · exact point (ht.pull ix) (hh.pull ix) (hp.pull ix)
        exact neighbor (ht.pull ix) (hh.pull ix) hb
          (missing := fun _ => false) (PT.const hb.input _) (hq.pull ix)
      exact neighbor (ht.pull ix) (hh.pull ix) hb (hm.pull ix) (Range.fixed false)
    exact Ready.fixed (hm.pull ix).boolRat

end IntervalSums.Machine.Gate
