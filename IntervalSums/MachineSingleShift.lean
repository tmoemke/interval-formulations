/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleLetter
public import IntervalSums.MachineScaleShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift slacks from production labels

The lower and upper physical cuts are inclusive in the ordinary
state. Only the first production of a nonempty interval has a tag.
-/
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

variable {t : (i : ι) → Fin (n i+1)} {h : ι → ℕ}
    {g : (i : ι) → Fin (2^K i) → ℚ}

theorem Prepared.readAt (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hK : PT R x (fun i => ticks (K i)))
    (hg : Observe R x (fun _ q => field q.val) g) :
    Prepared R x (label) (fun i => Automaton.readAt id (t i) (h i) (g i)) := by
  apply Prepared.additive ht.input
  intro κ ix y v hy hv
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  dsimp only at hv
  have st := hv.left.left
  have et := (hy.comp (ht.pull ix)).countNat
  have er := st.ordLevel.countNat.decNatEq (hy.comp (hh.pull ix)).countNat
  have span := (st.ordLo.countNat.decNatLe et).decAnd (et.decNatLe st.ordHi.countNat)
  have both := er.decAnd span
  apply hv.right.left.byOption
  · intro κ' j en
    exact (PT.const (hy.input.pull j) (ratField 0)).eq
      (fun z => by simp only [Function.comp_apply,priceAt,en])
  · intro κ' j b en hb
    let r := ix ∘ j
    let u : (i : κ') → Fin (2^K (r i)) :=
      fun i => ⟨(b i).val % 2^K (r i),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    unfold Catalog.fin at hb
    have hu := hg r _ u (hy.pull j)
      (hb.countNat.modNat ((hy.comp (hK.pull ix)).powTwo.pull j))
    exact ((both.pull j).decRat hu (b := fun _ => 0) (PT.const hb.input _)).eq
      (fun z => by simp only [Function.comp_apply,priceAt,en,id_eq,Nat.lt_succ_iff,r,u])

def shiftName {n H K : ℕ} (a : Grammar.Shifts n H K) :=
  pairKey Catalog.fin (pairKey Catalog.fin (pairKey (fun b => [b]) Catalog.fin)) a

theorem Prepared.shiftSlack {j : (i : ι) → Grammar.Shifts (n i) (H i) (K i)}
    (hH : PT R x (fun i => ticks (H i))) (hK : PT R x (fun i => ticks (K i)))
    (hj : PT R x (fun i => shiftName (j i))) :
    Prepared R x (label) (fun i =>
      Automaton.shiftSlack id (j i).1 (j i).2.1.val (j i).2.2) := by
  unfold shiftName pairKey Catalog.fin at hj
  apply Prepared.readAt hj.left hj.right.left hK
  intro κ ix y v hy hv
  have b := hy.comp (hj.right.right.left.pull ix)
  have z := hy.comp (hj.right.right.right.pull ix)
  have z' := Words.Dimensions.tick_add z (b := fun _ => 1) (PT.const hy.input _)
  have hh := hy.comp (hj.right.left.countNat.pull ix)
  have test := fun d => PT.shiftRecord d (hy.comp (hH.countNat.pull ix)) hh
    (hy.comp (hK.countNat.pull ix)) hv z'
  have one : PT _ _ (fun _ => ratField 1) := PT.const hy.input _
  have zero : PT _ _ (fun _ => ratField 0) := PT.const hy.input _
  have flag := (b.ite (test true) (test false)).eq
    (z := fun i => [decide (Shift.Records (H (ix i)) (j (ix i)).2.1.val (K (ix i))
      ((v i).val * 2^(j (ix i)).2.1.val) (j (ix i)).2.2.1 ((j (ix i)).2.2.2.val+1))])
    (fun i => by cases (j (ix i)).2.2.1 <;> rfl)
  exact ((one.divRat z.powTwo.natRat).subRat (flag.decRat one zero)).eq (fun _ => by simp)

end IntervalSums.Machine.Single
