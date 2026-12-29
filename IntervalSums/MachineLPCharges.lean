/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderLP
public import IntervalSums.GramDivisor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering a common denominator from the reader tape

A coefficient in a transition or final row pays for the length of its
own denominator. Taking the product of all such denominators therefore
uses at most the length of the tape in bits. This is a size argument,
so the machine never forms the product.
-/
namespace IntervalSums.Machine.ReaderData

def charge (l : List ℚ) : ℕ := (l.map (fun v => (ratField v).length)).sum

theorem charge_cons (a : ℚ) (l : List ℚ) :
    charge (a :: l) = (ratField a).length + charge l := by simp [charge]

theorem charge_append (a b : List ℚ) :
    charge (a ++ b) = charge a + charge b := by simp [charge]

def common (l : List ℚ) := (l.map Rat.den).prod

theorem common_pos (l : List ℚ) : 0 < common l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih => exact Nat.mul_pos a.den_pos ih

theorem common_le (l : List ℚ) : common l ≤ 2^charge l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [charge_cons,pow_add]
    exact Nat.mul_le_mul (bits_of_length a).lt.2.le ih

theorem charge_mem {l : List ℚ} {v : ℚ} (hv : v ∈ l) :
    (ratField v).length ≤ charge l ∧ v.den ∣ common l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [charge_cons,show common (a :: l) = a.den * common l by rfl]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨Nat.le_add_right _ _,dvd_mul_right _ _⟩
    · exact ⟨(ih hv).1.trans (Nat.le_add_left _ _),dvd_mul_of_dvd_right (ih hv).2 _⟩

theorem common_bound {l : List ℚ} {v : ℚ} {b : ℕ} (h : charge l ≤ b) (hv : v ∈ l) :
    Flow.TreeGram.Bound (common l) 1 (2^(b+b)) v := by
  obtain ⟨h₁,h₂⟩ := charge_mem hv
  rw [pow_add]
  exact (Signed.Gram.price_bound id v ((bits_of_length v).mono (h₁.trans h))
    (common_pos l) h₂).mono (Nat.mul_le_mul_left _
      ((common_le l).trans (Nat.pow_le_pow_right (by decide) h)))

theorem charge_rows {B : Type} (e : B → Tape) (f : B → List ℚ) (l : List B)
    (h : ∀ a, charge (f a) ≤ (e a).length) :
    charge (l.flatMap f) ≤ (table e l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.flatMap_cons,charge_append,table_cons,Frame.length_encode]
    have := h a
    omega

def coefficients (v : Vertex) := v.final :: v.cells.flatMap (fun c => [c.2])
def scalars (r : Reader) := r.flatMap coefficients
def values (b : Book) := b.readers.flatMap scalars

theorem vertex_charge (v : Vertex) : charge (coefficients v) ≤ (vertex v).length := by
  have hc : charge (v.cells.flatMap (fun c => [c.2])) ≤ (table (pairKey id ratField) v.cells).length := by
    have := charge_rows (pairKey id ratField) (fun c : Cell => [c.2]) v.cells (by
      intro c
      simp only [charge_cons,pairKey,Frame.length_encode,show charge [] = 0 by rfl]
      omega)
    exact this
  rw [coefficients,charge_cons,vertex,Frame.length_encode,Frame.length_encode]
  omega

theorem charge_le (b : Book) : charge (values b) ≤ size b := by
  have h := charge_rows reader scalars b.readers
    (fun r => charge_rows vertex coefficients r vertex_charge)
  rw [size,input,Frame.length_encode,Frame.length_encode]
  exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

end IntervalSums.Machine.ReaderData
