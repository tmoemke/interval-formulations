/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorCells
public import IntervalSums.ComparisonSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted endpoint tests on a physical cover

The cover and every source interval are half-open. The two endpoints
are read in bins of the prefix mass. A cut passes the test exactly when
its increment crosses the left bin boundary and starts before the right
boundary, with the indicated strict inequalities. Tied incidences stay
together. All estimates include covers with zero mass.
-/

namespace IntervalSums.Upper.Uniform
open Finset Classical
noncomputable section

structure Incidences (J : Type) where
  weight : J → ℝ
  cut : J → ℕ
  lo : ℕ
  hi : ℕ
  count : ℕ

namespace Incidences
variable {J : Type} [Fintype J] (g : Incidences J)

def inside (t : ℕ) := g.lo ≤ t ∧ t < g.hi

def localWeight (j : J) := if g.inside (g.cut j) then g.weight j else 0

def mass := Grid.total g.localWeight

def «prefix» := Grid.massBelow g.localWeight g.cut

theorem mass_nonneg : 0 ≤ g.mass := Grid.total_nonneg _

theorem prefix_mono : Monotone g.prefix := Grid.massBelow_mono _ _

theorem prefix_nonneg (y : ℕ) : 0 ≤ g.prefix y :=
  sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl

theorem prefix_le (y : ℕ) : g.prefix y ≤ g.mass := Grid.massBelow_le ..

def bin (y : ℕ) := ⌊g.count * g.prefix y / g.mass⌋₊

theorem bin_mono : Monotone g.bin :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (g.prefix_mono h) (Nat.cast_nonneg _)) g.mass_nonneg)

theorem bin_le (y : ℕ) : g.bin y ≤ g.count := by
  rcases g.mass_nonneg.eq_or_lt with hz|hp
  · simp [bin,← hz]
  apply le_trans (Nat.floor_mono ((div_le_iff₀ hp).mpr
    (mul_le_mul_of_nonneg_left (g.prefix_le y) (Nat.cast_nonneg (α := ℝ) g.count))))
  simp

/-- All occupied bins can be searched by the same comparison procedure
as the internal marks. -/
theorem realizes (d : ℕ) :
    ∃ (k : ℕ) (B : Comparison.Bins d k), k ≤ g.count ∧
      B.bin = (fun y => g.bin y.val) ∧
      ∀ y : Comparison.Number d, g.bin (B.cut (g.bin y.val)).val = g.bin y.val :=
  Comparison.realize (fun y => g.bin y.val) (fun _ _ h => g.bin_mono h) (fun y => g.bin_le y.val)

theorem same_bin {a b : ℕ} (hc : 0 < g.count) (h : g.bin b ≤ g.bin a) :
    g.prefix b - g.prefix a ≤ g.mass / g.count := by
  rcases g.mass_nonneg.eq_or_lt with hz|hp
  · rw [← hz,zero_div]
    exact sub_nonpos.mpr ((g.prefix_le b).trans (hz.ge.trans (g.prefix_nonneg a)))
  have he : g.count * g.prefix b / g.mass < g.count * g.prefix a / g.mass + 1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add_left
      ((Nat.cast_le (α := ℝ) |>.mpr h).trans (Nat.floor_le
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (g.prefix_nonneg a)) hp.le))) _)
  rw [div_lt_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne'] at he
  rw [le_div_iff₀ (by positivity : 0 < (g.count:ℝ))]
  linarith

def admit (a b t : ℕ) := g.inside t ∧ a < g.bin (t+1) ∧ g.bin t < b

omit [Fintype J] in
theorem inside_iff (t : ℕ) : g.inside t ↔ g.lo ≤ t ∧ t < g.hi := Iff.rfl

theorem sound {l u t : ℕ} (h : g.admit (g.bin l) (g.bin u) t) :
    l ≤ t ∧ t < u :=
  ⟨le_of_not_gt fun he => h.2.1.not_ge (g.bin_mono he),
    lt_of_not_ge fun he => h.2.2.not_ge (g.bin_mono he)⟩

theorem between {a b x y : ℕ} (hx : g.admit a b x) (hy : g.admit a b y)
    {t : ℕ} (hl : x ≤ t) (hu : t ≤ y) : g.admit a b t :=
  ⟨⟨hx.1.1.trans hl,hu.trans_lt hy.1.2⟩,
    hx.2.1.trans_le (g.bin_mono (Nat.succ_le_succ hl)),
    (g.bin_mono hu).trans_lt hy.2.2⟩

private def interval (a b : ℕ) :=
  let s := (range g.hi).filter (g.admit a b)
  if h : s.Nonempty then (s.min' h,s.max' h + 1) else (0,0)

private theorem interval_iff (a b t : ℕ) :
    (g.interval a b).1 ≤ t ∧ t < (g.interval a b).2 ↔ g.admit a b t := by
  let s := (range g.hi).filter (g.admit a b)
  have he (ht : g.admit a b t) : t ∈ s := mem_filter.mpr ⟨mem_range.mpr ht.1.2,ht⟩
  unfold interval
  dsimp only
  split
  · rename_i h
    exact ⟨fun h' => g.between (mem_filter.mp (min'_mem _ h)).2
      (mem_filter.mp (max'_mem _ h)).2 h'.1 (Nat.le_of_lt_succ h'.2),
      fun ht => ⟨min'_le _ _ (he ht),Nat.lt_succ_of_le (le_max' _ _ (he ht))⟩⟩
  rename_i h
  exact iff_of_false (fun h' => Nat.not_lt_zero t h'.2) (fun ht => h ⟨t,he ht⟩)

def cellsAt (T : ℕ → ℝ) (a b : ℕ) : Anchor.Cell × Anchor.Cell :=
  (⟨T (g.interval a b).1,1,zero_le_one⟩,⟨T (g.interval a b).2,1,zero_le_one⟩)

theorem cellsAt_iff {T : ℕ → ℝ} (ht : Anchor.Separated T) (a b t : ℕ) :
    Anchor.Certified T (g.cellsAt T a b).1 (g.cellsAt T a b).2 t ↔ g.admit a b t := by
  rw [← g.interval_iff,Anchor.Certified]
  refine and_congr ?_ ht.strict.lt_iff_lt
  change T (g.interval a b).1 + 1 ≤ T (t+1) ↔ _
  constructor
  · intro h
    exact Nat.le_of_lt_succ (ht.strict.lt_iff_lt.mp (by linarith))
  exact fun h => (ht _).trans (ht.strict.monotone (Nat.succ_le_succ h))

def cells := g.cellsAt (fun y => (y:ℝ))

theorem cells_iff (a b t : ℕ) :
    Anchor.Certified (fun y => (y:ℝ)) (g.cells a b).1 (g.cells a b).2 t ↔
      g.admit a b t :=
  g.cellsAt_iff (T := fun y => (y:ℝ)) (by intro i; simp) a b t

end Incidences
end
end IntervalSums.Upper.Uniform
