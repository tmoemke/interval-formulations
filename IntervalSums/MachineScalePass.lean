/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalePattern

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Eligibility and endpoint checks for a scalar price
-/
namespace IntervalSums.Machine
open Enumerate Geometry

variable {ι : Type} {R n H k q lo hi : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {z : (i : ι) → Z i} {t : ι → PriceData.Tests}

open Classical in
theorem PT.patternAllowed (p : Fin 96) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => [decide (Allowed (k i) 0 p (get (k i) 0 p))]) := by
  let c := (get 0 0 p).part
  have a := PT.patternIndex p 0 hk
  have j := PT.patternIndex p 1 hk
  have b := PT.patternIndex p 2 hk
  have v := hk.patternValid a j b
  have anc := (j.divNat hk.powTwo).decNatEq (m := fun _ => 0) (PT.const hk.input _)
  have key := (PT.patternCode c hk a j b).decNatEq (m := fun _ => p.val) (PT.const hk.input _)
  have left := (a.decNatEq j).decImplies (p := c = .right)
  have right := (b.decNatEq j).decImplies (p := c = .left)
  apply (v.decAnd (anc.decAnd (key.decAnd (left.decAnd right)))).eq
  intro i
  simp only [List.cons.injEq,and_true,decide_eq_decide]
  exact ⟨fun h => ⟨h.1,h.2.1,Fin.ext h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.valid,h.anc,congrArg Fin.val h.key,h.repeatLeft,h.repeatRight⟩⟩

theorem PT.decThree {u : ι → Fin 3 → Prop} [∀ i a, Decidable (u i a)]
    (hu : ∀ a, PT R x (fun i => [decide (u i a)])) :
    PT R x (fun i => [decide (∀ a, u i a)]) := by
  apply ((hu 0).decAnd ((hu 1).decAnd (hu 2))).eq
  intro i
  simp only [List.cons.injEq,and_true,decide_eq_decide]
  constructor
  · intro h a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · exact fun h => ⟨h 0,h 1,h 2⟩

theorem PT.decideBit {b : ι → Bool} (h : PT R x (fun i => [b i])) :
    PT R x (fun i => [decide (b i = true)]) :=
  h.eq (fun i => by cases b i <;> rfl)

theorem PT.scalePasses (p : Fin 96)
    (hz : PT R x (fun i => ScalePT.row (D i) (z i))) (hk : PT R x (fun i => ticks (k i)))
    (hl : PT R x (fun i => field (lo i))) (hr : PT R x (fun i => field (hi i)))
    (h0 : ∀ a, PT R x (fun i => [t i a 0])) (hq : ∀ a, PT R x (fun i => [t i a (q i)])) :
    PT R x (fun i => [(D i).passes (lo i) (hi i) (k i) (q i) p (z i) (t i)]) := by
  classical
  let c := (get 0 0 p).part
  have hc := hz
  unfold ScalePT.row at hc
  have cut := fun a => PT.scaleCut a hc.right.right.right
  have within := PT.decThree (u := fun i a => Uses c a →
      lo i ≤ (D i).cuts a (z i) ∧ (D i).cuts a (z i) ≤ hi i)
    (fun a => ((hl.decNatLe (cut a)).decAnd ((cut a).decNatLe hr)).decImplies)
  have ends := PT.decThree (u := fun i a => Uses c a →
      t i a 0 = true ∧ ¬ t i a (q i) = true)
    (fun a => ((h0 a).decideBit.decAnd (hq a).decideBit.decNot).decImplies)
  apply ((PT.patternAllowed p hk).decAnd (within.decAnd ends)).eq
  intro i
  simp only [PriceData.passes,List.cons.injEq,and_true,decide_eq_decide]
  rfl

end IntervalSums.Machine
