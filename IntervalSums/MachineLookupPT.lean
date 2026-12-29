/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAddressPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Keyed access to variable-length data

The scan compares the entire name on each record. If the names are
distinct and the key is present, one payload is returned, even when
the payload itself is empty.
-/
namespace IntervalSums.Machine

def assoc {α : Type} (key val : α → Tape) (l : List α) :=
  table (fun a => Frame.encode (key a) (val a)) l

theorem select_unique {α : Type} {key val : α → Tape} {v : α}
    (hk : ∀ a, key a = key v → a = v)
    {l : List α} (hu : l.Nodup) (hv : v ∈ l) :
    (l.flatMap fun a => if key a == key v then val a else []) = val v := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.nodup_cons] at hu
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hv with rfl | h
    · have hnil : (l.flatMap fun a => if key a == key v then val a else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro a ha
        have h : key a ≠ key v := fun e => hu.1 ((hk a e) ▸ ha)
        simp [h]
      rw [hnil]; simp
    · have e : key a ≠ key v := fun e => hu.1 ((hk a e).symm ▸ h)
      rw [ih hu.2 h]; simp [e]

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {A : ι → Type}
  {l : (i : ι) → List (A i)} {key val : (i : ι) → A i → Tape}
  {v : (i : ι) → A i}

theorem PT.lookup (h : PT R x (fun i => assoc (key i) (val i) (l i)))
    (g : PT R x (fun i => key i (v i)))
    (hk : ∀ i a, key i a = key i (v i) → a = v i)
    (hu : ∀ i, (l i).Nodup) (hv : ∀ i, v i ∈ l i) :
    PT R x (fun i => val i (v i)) := by
  unfold assoc at h
  have z := h.localInput
  have b := z.left.left.same (z.right.comp (g.pull (fun j : StepIndex l => j.1)))
  exact (h.collect (fun i a => if key i a == key i (v i) then val i a else [])
    (b.ite z.left.right (PT.const b.input []))).eq
      (fun i => select_unique (hk i) (hu i) (hv i))

end IntervalSums.Machine
