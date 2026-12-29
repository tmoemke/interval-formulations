/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsLookup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arithmetic for local tests

The endpoint tests are independent at a zero-length interval. At any
other step the link uses the change of two quotients computed separately.
-/
namespace IntervalSums.Machine.Words.Tests
open CutCounters CutStable CutLocal

variable {ι : Type} {R a b Q j p q u v r s t e : ι → ℕ} {x : ι → Tape}

theorem eq_pt (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => [decide (a i = b i)]) := by
  apply (ha.same hb).eq
  intro i
  have he : field (a i) = field (b i) ↔ a i = b i :=
    ⟨fun h => Codec.nat.injective h,congrArg field⟩
  apply congrArg (fun t => [t])
  exact Bool.eq_iff_iff.mpr (by simp [he])

theorem ite_pt {P : ι → Prop} [∀ i, Decidable (P i)]
    (hp : PT R x (fun i => [decide (P i)]))
    (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (if P i then a i else b i)) := by
  apply (hp.ite ha hb).eq
  intro i
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem mismatch_pt (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (mismatch (a i) (b i))) :=
  ite_pt (eq_pt ha hb) (a := fun _ => 0) (b := fun _ => 1)
    (PT.const ha.input _) (PT.const ha.input _)

theorem link_pt (hQ : PT R x (fun i => field (Q i))) (hp : PT R x (fun i => field (p i)))
    (hq : PT R x (fun i => field (q i))) (hu : PT R x (fun i => field (u i)))
    (hv : PT R x (fun i => field (v i))) (hr : PT R x (fun i => field (r i)))
    (hs : PT R x (fun i => field (s i))) :
    PT R x (fun i => field (link (Q i) (q i - p i) (u i) (v i) (r i) (s i))) := by
  have d := hq.subNat hp
  exact (mismatch_pt hr (hQ.minNat (hu.addNat d))).addNat
    (mismatch_pt hv (hQ.minNat (hs.addNat d)))


theorem local_pt (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => field (b i)))
    (hQ : PT R x (fun i => field (Q i))) (hj : PT R x (fun i => field (j i)))
    (hp : PT R x (fun i => field (p i))) (hq : PT R x (fun i => field (q i)))
    (hu : PT R x (fun i => field (u i))) (hv : PT R x (fun i => field (v i)))
    (hr : PT R x (fun i => field (r i))) (hs : PT R x (fun i => field (s i))) :
    PT R x (fun i => field (localTests (a i) (b i) (Q i) (j i) (p i) (q i)
      (u i) (v i) (r i) (s i))) := by
  have z : PT R x (fun _ => field 0) := PT.const ha.input _
  have f := ite_pt (eq_pt hj ha) (mismatch_pt hr z) z
  have g := ite_pt (eq_pt hj hb) (mismatch_pt hs z) z
  have d : PT R x (fun i => [decide (a i < j i ∧ j i ≤ b i)]) := by
    apply ((ha.ltNat hj).ite (Threshold.at_most hj hb) (PT.const ha.input [false])).eq
    intro i
    by_cases h : a i < j i <;> simp [h]
  exact (f.addNat g).addNat (ite_pt d (link_pt hQ hp hq hu hv hr hs) z)

theorem dyadic_pt (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => field (b i)))
    (ht : PT R x (fun i => ticks (t i))) (he : PT R x (fun i => ticks (e i)))
    (hj : PT R x (fun i => field (j i)))
    (hp : PT R x (fun i => field (p i))) (hq : PT R x (fun i => field (q i)))
    (hu : PT R x (fun i => Frame.encode (ticks (u i)) (ticks (v i))))
    (hv : PT R x (fun i => Frame.encode (ticks (r i)) (ticks (s i)))) :
    PT R x (fun i => field (localTests (a i) (b i) (2^min (t i) (e i)) (j i)
      (p i / 2^(t i - e i)) (q i / 2^(t i - e i)) (u i) (v i) (r i) (s i))) := by
  have d := (Threshold.tick_sub ht he).powTwo
  have m := (ht.countNat.minNat he.countNat).ticksNat
    (ht.count_bound.mono (fun _ => Nat.min_le_left _ _))
  exact local_pt ha hb m.powTwo hj (hp.divNat d) (hq.divNat d)
    hu.left.countNat hu.right.countNat hv.left.countNat hv.right.countNat

end IntervalSums.Machine.Words.Tests
