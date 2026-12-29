/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridFitPhysical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One allocation for all choices of common resolution

At distance k reserve the grid budget for the source resolution itself.
Every smaller common resolution then fits. Neither the objective nor
an address list participates in the choice of the allocation.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Anchor.Subdivision
  Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {m a q r k d t l P : ℕ}

theorem slots_mono (h : q ≤ r) (t l : ℕ) : slots q t l ≤ slots r t l := by
  unfold slots
  gcongr

theorem capacity_mono (h : q ≤ r) (t l : ℕ) : capacity q t l ≤ capacity r t l :=
  Nat.mul_le_mul_left _ (Nat.add_le_add (slots_mono h t l)
    (Nat.mul_le_mul_left _ (slots_mono h (t+1) l)))

/-- The physical rows use the full envelope, determined solely by
`selected`. The two fields for statistics of a particular execution
are unused here. Their zero values describe the empty execution. -/
def reserve (a s : ℕ) (h : s ≤ 2^a) : Allocation a where
  selected := s
  within := h
  retained := 0
  ancestors := Nat.zero_le _
  searches _ := ⟨0,Nat.zero_le _,fun _ => 0,by simp⟩

theorem reserve_envelope (B : Allocation a) (P k : ℕ) :
    (reserve a B.selected B.within).envelope P k = B.envelope P k := rfl

def family (m : ℕ) : AllocationFamily m where
  up k _ := reserve (m-k/2) (2^(m-k/2)) le_rfl
  verify k i := reserve (m-k/2) (2^(m-k/2) / 2^i) (Nat.div_le_self _ _)
  narrow _ _ := le_rfl
  grid k t l := reserve (m-k/2)
    (min (2^(m-k/2) / 2^l) (capacity (2^(m-k/2)) t l))
    ((min_le_left _ _).trans (Nat.div_le_self _ _))
  common k _ _ := 2^(m-k/2)
  coarser _ _ _ := le_rfl
  multiples _ _ _ := min_le_left _ _
  active _ _ _ := min_le_right _ _

theorem up_selected (m k : ℕ) (i : Fin (1+k)) :
    ((family m).up k i).selected = 2^(m-k/2) := rfl

theorem verify_selected (m k i : ℕ) :
    ((family m).verify k i).selected = 2^(m-k/2) / 2^i := rfl

theorem grid_selected (m k t l : ℕ) :
    ((family m).grid k t l).selected =
      min (2^(m-k/2) / 2^l) (capacity (2^(m-k/2)) t l) := rfl

theorem verify_pos (ht : t ≤ m-k/2) : 0 < ((family m).verify k t).selected := by
  rw [verify_selected]
  exact Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) ht) (Nat.two_pow_pos t)

theorem grid_room (h : q ≤ 2^(m-k/2)) (t l : ℕ) :
    min (q / 2^l) (capacity q t l) ≤ ((family m).grid k t l).selected :=
  min_le_min (Nat.div_le_div_right h) (capacity_mono h t l)

theorem Grid.room (G : Grid (m-k/2) q l) (t : ℕ) :
    min (q / 2^l) (capacity q t l) ≤ ((family m).grid k t l).selected :=
  grid_room (Nat.le_of_dvd (Nat.two_pow_pos _) G.common) t l

theorem budget_pos (ht : t ≤ d) (hl : l ≤ d) :
    0 < min (2^d / 2^l) (capacity (2^d) t l) := by
  have pos (i : ℕ) (h : i ≤ d) : 0 < 2^d / 2^i :=
    Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) h) (Nat.two_pow_pos i)
  apply lt_min (pos l hl)
  have := pos t ht
  unfold capacity slots
  positivity

theorem grid_pos (ht : t ≤ d) (hl : l ≤ d) (hd : d ≤ m-k/2) :
    0 < ((family m).grid k t l).selected :=
  (budget_pos ht hl).trans_le ((Grid.dyadic hl hd).room t)

variable {Ω : Type} (H : PhysicalHeader) {z : Ω → ℕ → ℝ} {g : Ω → ℝ}
    (W : ∀ ω, Witness (z ω) (D P k) (m-k/2) H.d H.f
      (perfect (m-k/2)).size (g ω) H.c)
    (hz : ∀ ω, Monotone (z ω))
    (seed : Seed (U P k) (pos_U P k))
    {R : Type} [Fintype R] (α u : R → ℝ)

/-- The same physical occurrence at source resolution 2^(m-k/2)
accepts the three lists for every smaller dyadic common resolution. -/
def dyadicLists (ht : t ≤ d) (hl : l ≤ d) (hd : d ≤ m-k/2)
    (cut : Lists (2^d) t l → ℝ) :
    PhysicalInput ((family m).grid k t l) H W hz seed (grid_pos ht hl hd)
      (keepAll (P := P) (k := k) _ H) (by simp) α u :=
  physicalLists _ H W hz seed (grid_pos ht hl hd) (keepAll _ H) (by simp) α u
    (Grid.dyadic hl hd) cut (by
      rw [card_empty,zero_add]
      exact (Grid.dyadic hl hd).room t)

end
end IntervalSums.Upper.NamedKey.GridFit
