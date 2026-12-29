/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleBlock
public import IntervalSums.MachineScalePending
public import IntervalSums.MachineScaleAll
public import IntervalSums.GramSliceMark

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Routing a mark using the stored turn suffix -/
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

open Comparison.Pivot.Band.MarkRoute
open Words.Dimensions Words.Threshold

variable {h z l d : ι → ℕ} {u : (i : ι) → Fin (2^k i)}
    {s : (i : ι) → Ordinary.State (n i) (H i) (D i) (S i)}
    {b p q : (i : ι) → Option (Fin (2^k i))}
    {v : (i : ι) → Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))}

theorem routeStart (hh : PT R x (fun i => ticks (h i)))
    (hl : PT R x (fun i => ticks (l i))) (hu : PT R x (fun i => ticks (u i).val)) :
    PT R x (fun i => field (start id (h i) (l i) (u i))) :=
  PT.tagOffset hl (tick_sub hh hl) hu

theorem pending_pt (hk : PT R x (fun i => ticks (k i)))
    (hh : PT R x (fun i => ticks (h i))) (hz : PT R x (fun i => field (z i)))
    (hl : PT R x (fun i => ticks (l i))) (hu : PT R x (fun i => ticks (u i).val)) :
    TestsPT R x (fun i => pending id (h i) (z i) (l i) (u i)) := by
  have a := routeStart (u := u) hh hl hu
  exact ((hl.countNat.ltNat hh.countNat).decAnd
    (((tick_sub hh hl).countNat.decNatLe hk.countNat).decAnd
      ((a.ltNat hz).decAnd (hz.ltNat (a.addNat hl.powTwo))))).truth

theorem active_pt (hk : PT R x (fun i => ticks (k i)))
    (hh : PT R x (fun i => ticks (h i))) (hz : PT R x (fun i => field (z i)))
    (hs : PT R x (fun i => Catalog.state (sk i) (s i)))
    (hb : PT R x (fun i => Catalog.opt Catalog.fin (b i))) :
    TestsPT R x (fun i => active id (h i) (z i) (s i,b i)) := by
  apply hb.byOption
  · intro κ ix he
    exact PT.falseBit (hb.input.pull ix) (fun i => by simp [active,he])
  · intro κ ix u he hu
    exact (pending_pt (u := u) (hk.pull ix) (hh.pull ix) (hz.pull ix)
      (hs.ordLevel.pull ix) hu).iffBit (fun i => by simp [active,he])

theorem origin_pt (hh : PT R x (fun i => ticks (h i)))
    (hs : PT R x (fun i => Catalog.state (sk i) (s i)))
    (hb : PT R x (fun i => Catalog.opt Catalog.fin (b i))) :
    PT R x (fun i => field (origin id (h i) (s i,b i))) := by
  apply hb.byOption
  · intro κ ix he
    exact (PT.const (hb.input.pull ix) (field 0)).eq
      (fun i => by simp only [Function.comp_apply,origin,he]; rfl)
  · intro κ ix u he hu
    exact (routeStart (u := u) (hh.pull ix) (hs.ordLevel.pull ix) hu).eq
      (fun i => by simp only [Function.comp_apply,origin,he]; rfl)

theorem bit_or {a b : ι → Prop} (ha : TestsPT R x a) (hb : TestsPT R x b) :
    TestsPT R x (fun i => a i ∨ b i) := by
  apply (ha.ite (PT.const ha.input [true]) hb).eq
  intro i
  by_cases h : a i <;> simp [h]

theorem bit_not {a : ι → Prop} (ha : TestsPT R x a) :
    TestsPT R x (fun i => ¬a i) :=
  (ha.ite (PT.const ha.input [false]) (PT.const ha.input [true])).eq
    (fun i => by by_cases h : a i <;> simp [h])

theorem source_pt (hh : PT R x (fun i => ticks (h i)))
    (hs : PT R x (fun i => Catalog.state (sk i) (s i)))
    (hb : PT R x (fun i => Catalog.opt Catalog.fin (b i))) :
    TestsPT R x (fun i => source (h i) (s i,b i)) := by
  have empty := (hb.same (PT.const hb.input [false])).eq (z := fun i =>
    [ScalePT.bit ((b i).isSome ≠ true)]) (fun i => by
      cases b i <;> simp [Catalog.opt])
  exact ((hs.ordLevel.countNat.decNatEq hh.countNat).truth.andBit
    (bit_not empty)).iffBit (fun i => by dsimp only [source]; cases b i <;> simp)

end IntervalSums.Machine.Single
