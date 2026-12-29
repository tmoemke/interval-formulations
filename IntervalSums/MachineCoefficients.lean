/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAssemble
public import IntervalSums.MachineBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Decoding the generated LP

The order of the fields determines all column names. The bit string
contains one dimension and two rectangular blocks. The reader supplies
zeros outside the stored rows. They are exactly the padded equations
of the original formulation.
-/
namespace IntervalSums.Machine.Blocks
set_option synthInstance.maxSize 65536
open Signed Signed.Gram
open Lookup (cells)

variable {C D : Type} (keys : List (Signed.Fields C D))

def positions := (primary keys ×ˢ primary keys) ++ (primary keys ×ˢ paired keys)

theorem position_count : (positions keys).length = 3*keys.length^2 := by
  rw [positions, List.length_append, List.length_product, List.length_product,
    primary_length, paired_length]
  ring

def encode (M : Output C D → Output C D → ℚ) : Tape :=
  unary keys.length ++ cells (first keys M) ++ cells (second keys M)

theorem encode_eq (M : Output C D → Output C D → ℚ) :
    encode keys M = unary keys.length ++ cells ((positions keys).map (Function.uncurry M)) := by
  unfold positions
  change _ = _ ++ cells (((List.product (primary keys) (primary keys)) ++ (List.product (primary keys) (paired keys))).map (Function.uncurry M))
  simp [encode, List.product, first, second, List.map_flatMap, cells,
    Function.comp_def, Function.uncurry]

def get {α : Type} [DecidableEq α] (i : α) : List α → List ℚ → ℚ
  | j :: js, r :: rs => if i = j then r else get i js rs
  | _, _ => 0

theorem get_map {α : Type} [DecidableEq α] (i : α) (js : List α) (f : α → ℚ) :
    get i js (js.map f) = if i ∈ js then f i else 0 := by
  induction js with
  | nil => simp [get]
  | cons j js ih =>
    by_cases h : i = j
    · simp [get, h]
    · simp [get, h, ih]

variable [DecidableEq C] [DecidableEq D]

def coefficient (bits : Tape) (i j : Output C D) : ℚ :=
  get (i,j) (positions keys) (Codec.rat.readMany (3*(count bits)^2) (rest bits)).1

theorem decode (G : Signed.Fields C D → Signed.Fields C D → ℚ)
    (hc : ∀ i, i ∈ keys) :
    coefficient keys (encode keys (row G)) = row G := by
  funext i j
  rw [coefficient, encode_eq, count_unary, rest_unary, ← position_count]
  have h := Codec.rat.readMany_flatMap ((positions keys).map (Function.uncurry (row G))) []
  rw [List.append_nil, List.length_map] at h
  change Codec.rat.readMany _ (cells _) = _ at h
  rw [h, get_map]
  have hm : (i,j) ∈ positions keys ↔ i ∈ primary keys := by
    have hj := columns_complete keys hc j
    rw [List.mem_append] at hj
    simp only [positions, List.mem_append, List.mem_product, ← and_or_left, hj, and_true]
  split
  · rfl
  · exact (padded_zero keys G hc i j (fun hi => ‹(i,j) ∉ positions keys› (hm.mpr hi))).symm

theorem generated (G : Signed.Fields C D → Signed.Fields C D → ℚ) (hn : keys.Nodup) :
    Assemble.output keys.length (input keys G) = encode keys (row G) := by
  rw [Assemble.output, Pairs.values, diag_first keys G hn, input_second, encode]

theorem assemble (G : Signed.Fields C D → Signed.Fields C D → ℚ) (hn : keys.Nodup) :
    let x := Assemble.source keys.length (input keys G)
    Assemble.Computes Assemble.program (16*x.length) x (encode keys (row G)) := by
  rw [← generated keys G hn]
  exact Assemble.computes _ _ (input_length keys G)

end IntervalSums.Machine.Blocks
