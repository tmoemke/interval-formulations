/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalScale

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact rational preprocessing

A compiled table stores only the cap, the distinct sorted scales and
the height. Evaluating a letter or a query uses one pass over the table.
-/
namespace IntervalSums.Scale.Rational
open Finset

structure Table where
  cap : ℚ
  scales : List ℚ
  height : ℕ
  deriving Repr

def prepare (n : ℕ) (ε : ℚ) (ys : List ℚ) : Table :=
  let R : ℚ := 8 * n / ε
  let L := ordered ys
  ⟨R,L,Nat.clog 2 n + L.length * Nat.clog 2 ⌈R⌉₊⟩

def Table.scale (u : Table) (x : ℚ) := u.cap * compress u.cap x u.scales

def Table.unit (u : Table) (x : ℚ) := ⌊u.scale x⌋₊

def Table.level (u : Table) (x : ℚ) := Nat.clog 2 ⌈u.scale x⌉₊

noncomputable section

def embed : ℚ ↪ ℝ := ⟨Rat.cast,Rat.cast_injective⟩
def asSet (ys : List ℚ) := ys.toFinset.map embed

theorem sorted_cast (ys : List ℚ) : realList (ordered ys) = (asSet ys).sort :=
  by
    change List.map embed (ys.toFinset.sort (· ≤ ·)) = (ys.toFinset.map embed).sort (· ≤ ·)
    apply Finset.map_sort
    intro a _ b _
    exact Rat.cast_le.symm

theorem mem_asSet {ys : List ℚ} {t : ℝ} : t ∈ asSet ys ↔ ∃ q ∈ ys, (q : ℝ) = t := by
  simp [asSet,embed]

theorem ceil_cast (x : ℚ) : ⌈(x : ℝ)⌉₊ = ⌈x⌉₊ := by
  have he (k : ℕ) : ⌈(x : ℝ)⌉₊ ≤ k ↔ ⌈x⌉₊ ≤ k := by
    rw [Nat.ceil_le,Nat.ceil_le]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem floor_cast (x : ℚ) : ⌊(x : ℝ)⌋₊ = ⌊x⌋₊ := by
  have he (k : ℕ) : k ≤ ⌊(x : ℝ)⌋₊ ↔ k ≤ ⌊x⌋₊ := by
    by_cases h : k = 0
    · simp [h]
    rw [Nat.le_floor_iff' h,Nat.le_floor_iff' h]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

variable {n : ℕ} {ε : ℚ} {ys : List ℚ}

theorem scale_eq (x : ℚ) :
    ((prepare n ε ys).scale x : ℝ) =
      let R : ℝ := 8 * n / (ε : ℝ)
      R * compress R (x:ℝ) (asSet ys).sort := by
  unfold Table.scale prepare
  dsimp only
  rw [Rat.cast_mul,compress_cast,sorted_cast]
  push_cast
  rfl

theorem height_eq :
    (prepare n ε ys).height = Scale.height n (asSet ys).card (8 * n / (ε : ℝ)) := by
  simp only [prepare,ordered,length_sort,asSet,card_map,Scale.height]
  rw [show 8 * (n:ℝ) / (ε:ℝ) = ((8 * (n:ℚ) / ε : ℚ) : ℝ) by push_cast; rfl,ceil_cast]

end
end IntervalSums.Scale.Rational
