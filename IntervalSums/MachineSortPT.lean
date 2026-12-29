/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRightFold
public import IntervalSums.MachineRatPTNat

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Stable ordering of rules by height

A pass inserts one record before the whole block of tied records.
This is the tie convention of the solver's merge sort. Two filters
suffice for insertion, with a binary comparison at each record.
-/
namespace IntervalSums.Machine
namespace Height

def above {α : Type} (h : α → Nat) (a b : α) := decide (h b ≤ h a)

theorem split {α : Type} (h : α → Nat) (a : α) (l : List α) :
    (a :: l).mergeSort (above h) =
      (l.mergeSort (above h)).filter (fun b => decide (h a < h b)) ++
        a :: (l.mergeSort (above h)).filter (above h a) := by
  have tr : ∀ a b c, above h a b → above h b c → above h a c := by
    simp only [above,decide_eq_true_eq]
    intros
    omega
  have tot : ∀ a b, (above h a b || above h b a) = true := by
    simp only [above,Bool.or_eq_true,decide_eq_true_eq]
    intros
    omega
  obtain ⟨u,v,hs,hl,hb⟩ := List.mergeSort_cons tr tot a l
  have hp := List.pairwise_mergeSort tr tot (a :: l)
  rw [hs,List.pairwise_append] at hp
  have hv := (List.pairwise_cons.mp hp.2.1).1
  have h₁ : ∀ b ∈ u, h a < h b := by
    simpa [above] using hb
  have h₂ : ∀ b ∈ v, h b ≤ h a := by
    simpa [above] using hv
  rw [hs,hl,List.filter_append,List.filter_append,
    List.filter_eq_self.mpr (show ∀ b ∈ u, decide (h a < h b) from
      fun b t => decide_eq_true (h₁ b t)),
    List.filter_eq_nil_iff.mpr (show ∀ b ∈ v, ¬decide (h a < h b) from
      fun b t => by simp [Nat.not_lt.mpr (h₂ b t)]),
    List.filter_eq_nil_iff.mpr (show ∀ b ∈ u, ¬above h a b from
      fun b t => by simp [above,Nat.not_le.mpr (h₁ b t)]),
    List.filter_eq_self.mpr hv,List.append_nil,List.nil_append]

def encode {α : Type} (h : α → Nat) (e : α → Tape) (a : α) :=
  Frame.encode (field (h a)) (e a)
end Height

theorem cmp_complement (a b : Nat) : (if decide (a < b) then [false] else [true]) = [decide (b ≤ a)] := by
  by_cases h : a < b
  · simp [h,Nat.not_le.mpr h]
  · simp [h,Nat.le_of_not_lt h]

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {A : ι → Type}
  {l : (i : ι) → List (A i)} {e : (i : ι) → A i → Tape}
  {ht : (i : ι) → A i → Nat}

theorem PT.sort (h : PT R x (fun i => table (Height.encode (ht i) (e i)) (l i))) :
    PT R x (fun i => table (Height.encode (ht i) (e i)) ((l i).mergeSort (Height.above (ht i)))) := by
  let code := fun i => Height.encode (ht i) (e i)
  let s := fun i (a : List (A i)) => table (code i) (a.mergeSort (Height.above (ht i)))
  have init : PT R x (fun i => s i []) := by simpa [s] using PT.const h.input []
  apply h.foldRight s init
  let tail := fun j : Back l => (suffix l j).mergeSort (Height.above (ht j.1))
  have hs : Short (fun j : Back l => R j.1) (fun j => table (code j.1) (tail j)) := by
    apply Short.subtable h.suffixShort
    · exact fun j _ ha => (List.mergeSort_perm _ _).mem_iff.mp ha
    · exact fun j => le_of_eq (List.length_mergeSort ..)
  have hc : Short (fun j : Back l => R j.1) (fun j => code j.1 (current l j)) :=
    h.reverseTable.localInput.left.output
  have z := PT.id (hc.pair hs)
  have a := z.right.localInput
  have b := a.right.left.left.ltNat a.left.left
  have pre := z.right.filterRows (fun j v => decide (ht j.1 (current l j) < ht j.1 v)) b
  have post := z.right.filterRows (fun j => Height.above (ht j.1) (current l j))
    ((b.ite (PT.const b.input [false]) (PT.const b.input [true])).eq
      (fun _ => cmp_complement _ _))
  exact (pre.append (z.left.pair post)).eq (fun j => by
    simp only [s,tail,Height.split,table_append,table_cons])

end IntervalSums.Machine
