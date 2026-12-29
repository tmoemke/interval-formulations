/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalePass
public import IntervalSums.MachineWordsLookup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a scalar report

Rows occur in the order of meeting distances, slots, cut positions and
mark indices. The mark ranges include both endpoints. Their lengths
supply all loop counters used to construct the local truth tables.
-/
namespace IntervalSums.Machine
open Enumerate

def ScalePT.marks (q : ℕ) (f : Fin 3 → ℕ → ℕ) :=
  table (fun a => table (fun v => field (f a v)) (List.range (q+1))) (List.finRange 3)

def ScalePT.slots (q : ℕ) (f : Fin 96 → Fin 3 → ℕ → ℕ) :=
  table (fun p => ScalePT.marks q (f p)) (List.finRange 96)

def ScalePT.report (m : ℕ) (f : Prices.Report) :=
  table (fun k => ScalePT.slots (Full.resolution m k) (f k)) (List.range (Full.cap m))

def ScalePT.tests (q : ℕ) (t : PriceData.Tests) :=
  table (fun a => table (fun v => [t a v]) (List.range (q+1))) (List.finRange 3)

variable {ι : Type} {R n H e m lo hi v r q : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {z : (i : ι) → Z i}
    {g : ι → Fin 96 → Fin 3 → ℕ → ℕ} {f : ι → Fin 3 → ℕ → ℕ}
    {t : ι → PriceData.Tests}

theorem PT.finAt {s : ℕ} {en : ι → Fin s → Tape} (p : Fin s)
    (h : PT R x (fun i => table (en i) (List.finRange s))) :
    PT R x (fun i => en i p) := by
  apply h.nth (v := fun _ => p) (j := fun _ => p.val) (PT.const h.input _)
  intro i
  rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact p.isLt),List.getElem_finRange]
  rfl

theorem PT.fixedTab {α : Type} (l : List α) (en : ι → α → Tape)
    (hx : Short R x) (h : ∀ a, PT R x (fun i => en i a)) :
    PT R x (fun i => table (en i) l) := by
  induction l with
  | nil => exact PT.const hx []
  | cons a l ih => exact (h a).pair ih

theorem PT.slotMarks (p : Fin 96) (h : PT R x (fun i => ScalePT.slots (q i) (g i))) :
    PT R x (fun i => ScalePT.marks (q i) (g i p)) := by
  unfold ScalePT.slots at h
  exact h.finAt p

theorem PT.testLength (h : PT R x (fun i => ScalePT.tests (q i) (t i))) :
    PT R x (fun i => ticks (q i)) := by
  unfold ScalePT.tests at h
  exact (Words.Threshold.tick_sub (h.finAt 0).size (b := fun _ => 1)
    (PT.const h.input _)).eq (by intro i; simp)

theorem PT.testAt (a : Fin 3) (h : PT R x (fun i => ScalePT.tests (q i) (t i)))
    (hv : PT R x (fun i => ticks (v i))) (hl : ∀ i, v i ≤ q i) :
    PT R x (fun i => [t i a (v i)]) := by
  unfold ScalePT.tests at h
  exact (h.finAt a).nth (v := v) hv (fun i => List.getElem?_range (Nat.lt_succ_of_le (hl i)))

variable [∀ i, Fintype (Z i)]

theorem PT.makeTests (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hz : PT R x (fun i => ScalePT.row (D i) (z i)))
    (hn : PT R x (fun i => field (n i))) (he : PT R x (fun i => field (e i)))
    (hs : PT R x (fun i => field (r i))) (hl : PT R x (fun i => field (lo i)))
    (hr : PT R x (fun i => field (hi i)))
    (hf : PT R x (fun i => ScalePT.marks (q i) (f i))) :
    PT R x (fun i => ScalePT.tests (q i)
      (fun a v => (D i).test (e i) (r i) (lo i) (hi i) (z i) a (f i a v))) := by
  unfold ScalePT.tests
  apply PT.fixedTab _ _ h.input
  intro a
  unfold ScalePT.marks at hf
  let idx := fun j : StepIndex (fun i => List.range (q i+1)) => j.1
  have b := hf.finAt a
  have u := b.localInput
  apply b.tabulate
  exact PT.scaleTest a (u.right.comp (h.pull idx)) (u.right.comp (hz.pull idx))
    (u.right.comp (hn.pull idx)) (u.right.comp (he.pull idx)) (u.right.comp (hs.pull idx))
    (u.right.comp (hl.pull idx)) (u.right.comp (hr.pull idx)) u.left

end IntervalSums.Machine
