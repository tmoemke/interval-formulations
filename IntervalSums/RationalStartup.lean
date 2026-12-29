/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalPreprocess
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cost of the transformed tables

One deduplication and merge sort suffice. Each lookup in the table
uses a single pass and a bounded number of arithmetic operations.
-/
namespace IntervalSums.Enumerate.Counted
open Scale.Rational

def start (n : ℕ) (ε : ℚ) (ys : List ℚ) : Scale.Rational.Table × ℕ :=
  let v := order ys
  let R : ℚ := 8*n / (ε/2)
  (⟨R,v.1,Nat.clog 2 n + v.1.length * Nat.clog 2 ⌈R⌉₊⟩,v.2 + 4*ys.length + 32)

def startup (i : ℕ) := 9*i^2 + 2 + 4*i + 32
def access (i : ℕ) := 8*i + 32

theorem start_spec (n : ℕ) (ε : ℚ) (ys : List ℚ) :
    (start n ε ys).1 = prepare n (ε/2) ys ∧ (start n ε ys).2 ≤ startup ys.length := by
  obtain ⟨ho,hp⟩ := order_spec ys
  dsimp only [start,prepare,startup]
  rw [ho]
  exact ⟨rfl,by omega⟩

def transform (u : Scale.Rational.Table) (x : ℚ) : (ℚ × ℕ × ℕ) × ℕ :=
  let z := pass u.cap x u.scales
  let y := u.cap * z.1
  ((y,⌊y⌋₊,Nat.clog 2 ⌈y⌉₊),z.2+16)

theorem transform_spec (n : ℕ) (ε : ℚ) (ys : List ℚ) (x : ℚ) :
    let u := (start n ε ys).1
    (transform u x).1 = (u.scale x,u.unit x,u.level x) ∧
      (transform u x).2 ≤ access ys.length := by
  intro u
  have he : u.scales.length ≤ ys.length := by
    unfold u
    rw [(start_spec n ε ys).1]
    simp only [prepare,ordered,Finset.length_sort]
    exact List.toFinset_card_le ys
  obtain ⟨ha,hb⟩ := pass_spec u.cap x u.scales
  dsimp only [transform,access]
  rw [ha]
  exact ⟨rfl,by omega⟩

def arithmetic (i m z visits : ℕ) (localWork : ℕ → ℕ → ℕ) :=
  startup i + visits * (localWork m z * access i)

theorem overhead {R i : ℕ} (hr : 1024 ≤ R) (hi : i ≤ R) :
    Within R (startup i) 12 ∧ Within R (access i) 6 := by
  constructor
  · unfold startup
    bound_poly
  · unfold access
    bound_poly

end IntervalSums.Enumerate.Counted

