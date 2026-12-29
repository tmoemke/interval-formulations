/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineIdentity
public import IntervalSums.GramMatrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two coefficient blocks of the Gram formulation

The equation indices are the primary columns. For the other columns the
positive lookup comes before the negative lookup. Rows follow the key
order in both blocks. Consequently each input entry G j i is used twice
in equation i, as G j i and as its negative. This convention requires no
symmetry hypothesis on G.

When the keys enumerate all fields without repetitions, every column is
present once and each omitted padded row is identically zero.
-/
namespace IntervalSums.Machine.Blocks
open Signed Signed.Gram

variable {C D : Type}

def pos (j : Signed.Fields C D) : Output C D := some (.inl (.inr (.inr j)))
def neg (j : Signed.Fields C D) : Output C D := some (.inl (.inr (.inl j)))

variable (keys : List (Signed.Fields C D))

def primary := keys.map column
def paired := keys.flatMap fun j => [pos j, neg j]

def first (M : Output C D → Output C D → Rat) : List Rat :=
  (primary keys).flatMap fun i => (primary keys).map (M i)

def second (M : Output C D → Output C D → Rat) : List Rat :=
  (primary keys).flatMap fun i => (paired keys).map (M i)

def input (G : Signed.Fields C D → Signed.Fields C D → Rat) : List Rat :=
  keys.flatMap fun i => keys.map fun j => G j i

theorem input_length (G : Signed.Fields C D → Signed.Fields C D → Rat) :
    (input keys G).length = keys.length^2 := by
  simp [input, List.length_flatMap, Nat.pow_two]

theorem primary_length : (primary keys).length = keys.length := by simp [primary]

theorem paired_length : (paired keys).length = 2*keys.length := by
  simp [paired, List.length_flatMap, Nat.mul_comm]

theorem column_injective : Function.Injective (column (C := C) (D := D)) := by
  intro i j h
  have e := congrArg equation h
  rwa [equation_column, equation_column, Option.some.injEq] at e

theorem paired_padded (j : Output C D) (h : j ∈ paired keys) : equation j = none := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rfl

theorem columns_complete (hc : ∀ i, i ∈ keys) (j : Output C D) :
    j ∈ primary keys ++ paired keys := by
  have h₀ (i : Signed.Fields C D) : column i ∈ primary keys ++ paired keys :=
    List.mem_append_left _ (List.mem_map_of_mem (hc i))
  have h₁ (i : Signed.Fields C D) : pos i ∈ primary keys ++ paired keys :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hc i, List.mem_cons_self⟩)
  have h₂ (i : Signed.Fields C D) : neg i ∈ primary keys ++ paired keys :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hc i, by simp⟩)
  rcases j with _|((c|k|k)|d)
  · exact h₀ none
  · exact h₀ (some (.inl c))
  · exact h₂ k
  · exact h₁ k
  · exact h₀ (some (.inr d))

theorem paired_nodup (hn : keys.Nodup) : (paired keys).Nodup := by
  induction keys with
  | nil => simp [paired]
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    have h := ih hn.2
    have ha := hn.1
    simp [paired, pos, neg] at h ⊢
    exact ⟨ha, h⟩

theorem columns_nodup (hn : keys.Nodup) : (primary keys ++ paired keys).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hn.map column_injective, paired_nodup keys hn, ?_⟩
  intro i hi j hj he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
  have e := paired_padded keys j hj
  rw [← he, equation_column] at e
  contradiction

variable (G : Signed.Fields C D → Signed.Fields C D → Rat)
variable [DecidableEq C] [DecidableEq D]

theorem padded_zero (hc : ∀ i, i ∈ keys) (i j : Output C D) (hi : i ∉ primary keys) :
    row G i j = 0 := by
  have hp := (List.mem_append.mp (columns_complete keys hc i)).resolve_left hi
  rw [row, paired_padded keys i hp]
  rfl

theorem row_primary (i j : Signed.Fields C D) :
    row G (column i) (column j) = if j = i then 1 else 0 := by
  rw [row, equation_column]
  rcases j with _|(_|_) <;> rfl

theorem row_pos (i j : Signed.Fields C D) : row G (column i) (pos j) = G j i := by
  rw [row, equation_column]
  rfl

theorem row_neg (i j : Signed.Fields C D) : row G (column i) (neg j) = -G j i := by
  rw [row, equation_column]
  rfl

private theorem indices (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem diag_first (hn : keys.Nodup) :
    Identity.diag keys.length = first keys (row G) := by
  have hp : primary keys = (List.finRange keys.length).map (fun i => column (keys.get i)) := by
    change primary keys = (List.finRange keys.length).map (column ∘ keys.get)
    rw [← List.map_map, List.map_get_finRange]
    rfl
  rw [Identity.diag, first, hp, ← indices, List.flatMap_map, List.flatMap_map]
  apply congrArg (fun f => (List.finRange keys.length).flatMap f)
  funext i
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, row_primary, hn.get_inj_iff, Fin.val_inj]
  by_cases e : i = j <;> simp [e, eq_comm]

theorem input_second :
    (input keys G).flatMap (fun x => [x, -x]) = second keys (row G) := by
  simp only [input, second, primary, paired, List.flatMap_assoc, List.flatMap_map,
    List.map_flatMap, List.map_cons, List.map_nil, row_pos, row_neg]

end IntervalSums.Machine.Blocks
