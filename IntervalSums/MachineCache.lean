/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineMatrix
public import IntervalSums.EnumerateScaleProducts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit-level reads of the prepared scale table

The cached dynamic program builds this table once. Its first two fields
are the cap and the integer height, followed by its distinct sorted scales.
All fields use the same signed rational encoding. The theorem below bounds
the actual tape input for a lookup in terms of the original input sizes.
The cost of constructing the table and applying the scale transformation
is separate from that of a lookup.
-/

namespace IntervalSums.Machine.Cache

open Enumerate

def row (u : Scale.Rational.Table) : List ℚ := u.cap :: (u.height : ℚ) :: u.scales

def tape (u : Scale.Rational.Table) := Codec.rat.list.list.encode [row u]

def request (u : Scale.Rational.Table) (i : ℕ) := Query.input 0 i (tape u)

theorem read (u : Scale.Rational.Table) (i : Fin (row u).length) :
    Query.Computes (request u i) (ratField ((row u).get i)) := by
  have h := Lookup.matrix_query [()] (row u) (fun _ x => x) ⟨0, by decide⟩ i
  simpa [request, tape, matrixTape] using h

theorem length_request {u : Scale.Rational.Table} {w : ℕ} (i : Fin (row u).length)
    (h : ∀ x ∈ row u, Bits w x) :
    (request u i).length ≤ (row u).length * (4*w+5) + 4 := by
  have he := Codec.rat.length_list_le (row u) (k := 4*w+3)
    (fun x hx => bits_length (h x hx))
  change (unary 0 ++ (unary i ++ (unary 1 ++ (Codec.rat.list.encode (row u) ++ [])))).length ≤ _
  rw [List.append_nil, List.length_append, List.length_append, List.length_append,
    length_unary, length_unary, length_unary]
  rw [show 4*w+3+1 = 4*w+4 by omega] at he
  rw [Nat.mul_succ]
  omega

variable {b n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    (d : Data P) (ε : ℚ) (q : Input I)

/-- This is the first component passed to the solver by `Data.cached`. -/
def prepared := (Counted.start n ε (q.data.map d.scale)).1

theorem prepared_eq : prepared d ε q = d.table ε q :=
  (Counted.start_spec n ε (q.data.map d.scale)).1

def width (b m : ℕ) := max (Bits.capBits (b+2)) (digits (Data.heightBits b m) + 1)

theorem height_bits {k m : ℕ} (h : k ≤ m) : Bits (digits m + 1) (k : ℚ) := by
  apply Bits.of_lt
  · simpa using h.trans_lt (show m < 2 ^ digits m from Nat.lt_log2_self)
  · have hh : 1 < 2 ^ digits m := Nat.one_lt_two_pow (by simp [digits])
    simpa using hh

theorem row_bits (h : d.Size ε b) :
    ∀ x ∈ row (prepared d ε q), Bits (width b q.data.length) x := by
  rw [prepared_eq]
  intro x hx
  simp only [row, List.mem_cons] at hx
  rcases hx with rfl | rfl | hs
  · exact (h.scalar_inputs q).2.2.2.2.mono (Nat.le_max_left _ _)
  · exact (height_bits (h.table_le q)).mono (Nat.le_max_right _ _)
  · exact (h.sorted_bits q x hs).mono (by unfold width Bits.capBits; omega)

theorem length_row : (row (prepared d ε q)).length ≤ q.data.length + 2 := by
  rw [prepared_eq]
  have h := Bits.ordered_length (q.data.map d.scale)
  rw [List.length_map] at h
  exact Nat.succ_le_succ (Nat.succ_le_succ h)

/-- The same four-tape machine reads the cap, height or any ordered scale
from the actual cached table. The lookup charge is linear in this encoding. -/
theorem cached (h : d.Size ε b) (i : Fin (row (prepared d ε q)).length) :
    let u := prepared d ε q
    (request u i).length ≤ (q.data.length + 2) * (4 * width b q.data.length + 5) + 4 ∧
      Query.Computes (request u i) (ratField ((row u).get i)) := by
  exact ⟨(length_request i (row_bits d ε q h)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (length_row d ε q)) _), read _ i⟩

end IntervalSums.Machine.Cache
