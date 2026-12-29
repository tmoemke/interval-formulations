/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCatalog
public import IntervalSums.MachineRatPTTicks
public import IntervalSums.MachineWordsLookup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating a monotone row without enumerating arbitrary vectors

A step tries each possible head with every shorter row. Rejected
pairs are included in the running time. No shorter table has more
rows than the final one, by the zero-padding injection.
-/
namespace IntervalSums.Machine.Catalog
open Enumerate
variable {ι : Type} {R C s : ι → ℕ} {x : ι → Tape}

theorem allowed_pt {a : (i : ι) → Fin (C i)} {v : (i : ι) → ListCode.Lists (s i) (C i)}
    (h : PT R x (fun i => Frame.encode (fin (a i)) (sorted (v i)))) :
    PT R x (fun i => [Row.allowed (a i) (v i)]) := by
  have st := h.right
  unfold sorted vec at st
  have hs := st.size.eq (z := fun i => ticks (s i)) (by simp)
  have ht := (PT.const hs.input (field 0)).ltNat hs.countNat
  apply ht.split
  · have u := ht.pull (fun j : {i // decide (0 < s i) = false} => j.val)
    exact (PT.const u.input [true]).eq (by intro j; rw [Row.allowed,dif_neg (of_decide_eq_false j.property)])
  let ind := fun j : {i // decide (0 < s i) = true} => j.val
  have z := st.pull ind
  have t := z.nth (v := fun j => ⟨0,of_decide_eq_true j.property⟩) (j := fun _ => 0)
    (PT.const z.input []) (by
      intro j
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact of_decide_eq_true j.property),
        List.getElem_finRange]
      rfl)
  have u := Words.Threshold.at_most (h.left.pull ind).countNat t.countNat
  exact u.eq (by intro j; rw [Row.allowed,dif_pos (of_decide_eq_true j.property)]; rfl)

theorem extend_pt {p : (i : ι) → Fin (C i) × ListCode.Lists (s i) (C i)}
    (h : PT R x (fun i => pairKey fin sorted (p i))) :
    PT R x (fun i => table sorted (Row.extend (p i)).toList) := by
  have t := allowed_pt (a := fun i => (p i).1) (v := fun i => (p i).2) h
  apply (t.ite (h.pair (PT.const h.input [])) (PT.const h.input [])).eq
  intro i
  unfold Row.extend
  split
  · simp only [Option.toList_some,table_cons]
    exact congrArg (fun y => Frame.encode y []) (vec_cons (fun _ => fin) (p i).1 (p i).2.val).symm
  · rfl

theorem row_width {s C : ℕ} (v : ListCode.Lists s C) :
    (sorted v).length ≤ s * (2*C+1) := by
  unfold sorted vec table
  apply Nat.le_trans (rows_bound _ C ?_)
  · simp
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  simp [fin,ticks]

theorem rows_pt (hc : PT R x (fun i => ticks (C i))) (hs : PT R x (fun i => ticks (s i)))
    (hp : ∀ i, 0 < C i)
    (hb : Bound R (fun i => (Enumerate.rows (C i) (s i)).entries.length)) :
    PT R x (fun i => table sorted (Enumerate.rows (C i) (s i)).entries) := by
  let L := fun i k => (Enumerate.rows (C i) k).entries
  let idx := fun j : (i : ι) × Fin (s i) => j.1
  let state := fun i k => Frame.encode (ticks (C i)) (table sorted (L i k))
  have hz : Short (fun j => R (idx j)) (fun j => table sorted (L j.1 j.2.val)) := by
    refine ((hb.mul (((hs.count_bound.mul ((hc.count_bound.scale 2).inc 1)).scale 2).inc 1)).pull idx).mono ?_
    intro j
    refine (rows_bound _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro u hu
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
      exact (row_width v).trans (Nat.mul_le_mul_right _ j.2.isLt.le)
    · rw [List.length_map]
      unfold L idx
      rw [Enumeration.length,Enumeration.length]
      exact monotone_nat_of_le_succ (Row.length_mono (hp j.1)) j.2.isLt.le
  have z := PT.id (Short.pair (hc.output.pull idx) hz)
  have prod := z.left.finRows.depProduct z.right
  have step := prod.filterMapRows (B := fun j => ListCode.Lists (j.2.val+1) (C j.1))
    (f := fun _ => sorted) (fun _ => Row.extend) (extend_pt prod.localInput.left)
  have init : PT R x (fun i => state i 0) := hc.pair (PT.const hc.input (Frame.encode [] []))
  have g := hs.iter state init (z.left.pair (step.eq (by intro j; simp only [L,Enumerate.rows]; rfl)))
  exact g.right

end IntervalSums.Machine.Catalog
