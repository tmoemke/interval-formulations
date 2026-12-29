/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleLogic
public import IntervalSums.MachineOrdCases
public import IntervalSums.EnumerateRules

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading an ordinary state and checking a truncated gap
-/
namespace IntervalSums.Machine
open Catalog Ordinary

variable {ι : Type} {R n H D : ι → ℕ} {x y : ι → Tape}
    {A S : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → State (n i) (H i) (D i) (S i)}
    {m : (i : ι) → Move (n i) (A i)}
    {b : (i : ι) → Flow.Branch (S i)}

theorem PT.ordLevel (h : PT R x (fun i => state (e i) (s i))) :
    PT R x (fun i => ticks (s i).level.val) := by
  unfold state pairKey at h
  exact h.left

theorem PT.ordLo (h : PT R x (fun i => state (e i) (s i))) :
    PT R x (fun i => ticks (s i).lo.val) := by
  unfold state pairKey at h
  exact h.right.left

theorem PT.ordHi (h : PT R x (fun i => state (e i) (s i))) :
    PT R x (fun i => ticks (s i).hi.val) := by
  unfold state pairKey at h
  exact h.right.right.left

theorem PT.ordFirst (h : PT R x (fun i => state (e i) (s i))) :
    PT R x (fun i => e i (s i).first) := by
  unfold state pairKey at h
  exact h.right.right.right.left

theorem PT.ordLast (h : PT R x (fun i => state (e i) (s i))) :
    PT R x (fun i => e i (s i).last) := by
  unfold state pairKey at h
  exact h.right.right.right.right.left

theorem PT.ordLeft (h : PT R x (fun i => state (e i) (s i))) :
    PT R x (fun i => field (s i).left.val) := by
  unfold state pairKey at h
  exact h.right.right.right.right.right.left

theorem PT.ordRight (h : PT R x (fun i => state (e i) (s i))) :
    PT R x (fun i => field (s i).right.val) := by
  unfold state pairKey at h
  exact h.right.right.right.right.right.right

theorem PT.truncate {v : ι → ℕ} (h : PT R x (fun i => field (v i)))
    (hd : PT R x (fun i => field (D i))) :
    PT R x (fun i => field (Truncation.tau (D i) (v i))) := by
  have shift := (h.tickDigits.countNat.subNat hd).ticksNat
    (h.tickDigits.count_bound.mono (fun _ => Nat.sub_le _ _))
  exact ((h.divNat shift.powTwo).mulNat shift.powTwo).eq (fun i => by
    simp only [Truncation.tau,Truncation.shift,← Nat.log2_eq_log_two]
    rfl)

theorem PT.stateEq {a b : (i : ι) → S i} [∀ i, DecidableEq (S i)]
    (h : PT R x (fun i => e i (a i))) (g : PT R x (fun i => e i (b i)))
    (he : ∀ i, Function.Injective (e i)) :
    PT R x (fun i => [decide (a i = b i)]) := by
  apply (h.same g).eq
  intro i
  simp only [List.cons.injEq,and_true]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,decide_eq_true_iff,(he i).eq_iff])

theorem PT.finEq {a b : (i : ι) → Fin (n i)}
    (h : PT R x (fun i => ticks (a i).val)) (g : PT R x (fun i => ticks (b i).val)) :
    PT R x (fun i => [decide (a i = b i)]) :=
  (h.countNat.decNatEq g.countNat).eq (fun i => by simp [Fin.ext_iff])

theorem PT.shifted {v : ι → ℕ}
    (h : PT R x (fun i => field (v i))) (hl : PT R x (fun i => ticks (n i)))
    (hd : PT R x (fun i => field (D i))) :
    PT R x (fun i => field (Truncation.tau (D i) (2^(n i) + v i))) :=
  (hl.powTwo.addNat h).truncate hd

theorem PT.ordBoundary {a b : ι → ℕ} (h : PT R x (fun i => state (e i) (s i)))
    (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => [decide ((s i).boundary = (a i,b i))]) := by
  apply ((h.ordLeft.decNatEq ha).decAnd (h.ordRight.decNatEq hb)).eq
  intro i
  simp [State.boundary]

end IntervalSums.Machine
