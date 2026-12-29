/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Assign consecutive records to each pivot -/
namespace IntervalSums.Machine.Physical.Walk
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Batch Budget Upper.Uniform Finset Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096


abbrev Cuts (P R : ℕ) := ListCode.Lists (P+1) (R+1)

variable {P R : ℕ}

def diff (c : Cuts P R) (i : Fin P) : ℕ := (c.val i.succ).val - (c.val i.castSucc).val

theorem telescope (P : ℕ) (g : Fin (P+1) → ℕ) (hg : Monotone g) :
    (∑ i : Fin P, (g i.succ - g i.castSucc)) + g 0 = g (Fin.last P) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun i => g i.succ) (fun _ _ h => hg (Fin.succ_le_succ_iff.mpr h))
    simp only [Fin.succ_last,Fin.castSucc_zero] at *
    have hl := hg (show (0 : Fin (P+2)) ≤ (0 : Fin (P+1)).succ from Fin.zero_le _)
    change g (Fin.succ 0) - g 0 +
      (∑ i : Fin P, (g i.succ.succ - g i.castSucc.succ)) + g 0 = _
    rw [add_right_comm,Nat.sub_add_cancel hl,add_comm]
    exact h

theorem total (c : Cuts P R) : ∑ i, diff c i ≤ R := by
  have h := telescope P (fun j => (c.val j).val) (fun _ _ h => c.property h)
  exact (Nat.le_add_right _ _).trans (h.trans_le (Nat.le_of_lt_succ (c.val _).isLt))

def pref (l : Fin P → ℕ) (k : ℕ) := ∑ i : Fin P with i.val < k, l i

theorem mono (l : Fin P → ℕ) : Monotone (pref l) :=
  fun _ _ h => sum_le_sum_of_subset
    (fun _ e => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp e).2 h⟩)

theorem next (l : Fin P → ℕ) (j : Fin P) :
    pref l (j.val+1) = pref l j.val + l j := by
  have he : (univ.filter fun i : Fin P => i.val < j.val+1) =
      insert j (univ.filter fun i : Fin P => i.val < j.val) := by
    ext i
    simp [Fin.ext_iff]
    omega
  rw [pref,pref,he,sum_insert (by simp),add_comm]

theorem realize (l : Fin P → ℕ) (h : ∑ i, l i ≤ R) :
    ∃ c : Cuts P R, diff c = l := by
  let c : Cuts P R := ⟨fun i => ⟨pref l i.val,Nat.lt_succ_of_le
    ((sum_le_sum_of_subset (filter_subset _ _)).trans h)⟩,
    fun _ _ h => mono l h⟩
  refine ⟨c,funext fun j => ?_⟩
  change pref l (j.val+1) - pref l j.val = l j
  rw [next,Nat.add_sub_cancel_left]

def place (c : Cuts P R) (i : Fin P) (j : Fin R) (h : j.val < diff c i) : Fin R :=
  ⟨(c.val i.castSucc).val + j.val,by
    unfold diff at h
    have := (c.val i.succ).isLt
    omega⟩

theorem place_inj (c : Cuts P R) {i i' : Fin P} {j j' : Fin R}
    (h : j.val < diff c i) (h' : j'.val < diff c i')
    (e : place c i j h = place c i' j' h') : i = i' ∧ j = j' := by
  have eq := congrArg Fin.val e
  simp only [place] at eq
  unfold diff at h h'
  rcases lt_trichotomy i i' with hl|rfl|hl
  · have H : (c.val i.succ).val ≤ (c.val i'.castSucc).val :=
      c.property (show i.succ ≤ i'.castSucc from Nat.succ_le_of_lt hl)
    omega
  · exact ⟨rfl,Fin.ext (Nat.add_left_cancel eq)⟩
  · have H : (c.val i'.succ).val ≤ (c.val i.castSucc).val :=
      c.property (show i'.succ ≤ i.castSucc from Nat.succ_le_of_lt hl)
    omega

end
end IntervalSums.Machine.Physical.Walk
