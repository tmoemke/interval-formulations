/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorBuild
public import IntervalSums.AnchorEnergy
public import IntervalSums.AnchorQuantile
public import IntervalSums.AnchorPivots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Short anchor descriptions

Apply the two-root construction to the actual sorted thresholds of a rank
block. The estimated rank and the ambiguity charge use the same final
cells. In physical coordinates the ambiguity is identically zero under
the stated bound on the ratio between scale and resolution.
-/

namespace IntervalSums.Anchor
open Finset Subdivision
noncomputable section

def localBits (D : ℕ) := Nat.clog 2 ((D^4)^D)

theorem localBits_cover (D : ℕ) : ((D : ℝ)^4)^D ≤ (2 : ℝ)^localBits D := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ((D^4)^D)

def estimate (B : Marks.Block) (q : ℕ) (T : ℕ → ℝ) (cells : ℕ → Cell) (a : ℕ) :=
  (B.origin : ℝ) +
    (∑ i ∈ range (q-1), if (cells i).lo ≤ T a then (1 : ℝ) else 0) * B.width / q

/-- Two coarse root shapes and a family of refined local positions. -/
structure BlockDescription (B : Marks.Block) (m D : ℕ) (T : ℕ → ℝ) (g : ℝ) where
  l : Shape
  r : Shape
  count : l.marks + r.marks = 2^m - 1
  left_rule : Shape.Allowed m D 0 l
  right_rule : Shape.Allowed m D 0 r
  cells : ℕ → Cell
  placed : ∀ i ∈ range (2^m-1), (cells i).Contains (T (B.mark (2^m) (i+1)))
  apart : Partitioned (range (2^m-1)) cells
  final : ∀ i ∈ range (2^m-1),
    Final D g ((2^m : ℕ) : ℝ) (multiplicity (range (2^m-1)) cells i) (cells i)

theorem construct (B : Marks.Block) (m D f : ℕ) (T : ℕ → ℝ) (ht : Separated T)
    (hz : 0 ≤ T B.lo) (hg : T (B.hi+1) - T B.lo ≤ (2 : ℝ)^f) :
    Nonempty (BlockDescription B m D T (2^f)) := by
  let z := fun i => T (B.mark (2^m) (i+1))
  have h (i) (_ : i ∈ range (2^m-1)) : T B.lo ≤ z i ∧ z i - T B.lo ≤ (2 : ℝ)^f := by
    obtain ⟨hl, hr⟩ := B.mark_bounds (2^m) (i+1)
    exact ⟨ht.strict.monotone hl, (sub_le_sub (ht.strict.monotone hr) le_rfl).trans hg⟩
  obtain ⟨l,r,cells,hn,hl,hr,hv⟩ := two_roots D m (localBits D) f hz h rfl (localBits_cover D)
  rw [card_range] at hn
  exact ⟨⟨l, r, hn, hl, hr, cells, hv.placed, hv.apart,
    fun i hi => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hv.final i hi⟩⟩

namespace BlockDescription
variable {B : Marks.Block} {m D P : ℕ} {T : ℕ → ℝ} {g : ℝ} (u : BlockDescription B m D T g)

def ambiguous (a : ℕ) := ambiguity (range (2^m-1)) u.cells T a

theorem error (ht : Separated T) {a : ℕ} (ha : B.lo ≤ a ∧ a ≤ B.hi) :
    |estimate B (2^m) T u.cells a - (B.rank a : ℝ)| ≤
      (1 + (u.ambiguous a : ℝ)) * B.width / ((2^m : ℕ) : ℝ) :=
  rank_error B (Nat.two_pow_pos _) ha ht u.cells u.placed

theorem physical_exact (ht : Separated T) (hD : 2 ≤ D)
    (hg : g / ((2^m : ℕ) : ℝ) ≤ (2 : ℝ)^(D-2)) (a : ℕ) :
    u.ambiguous a = 0 := by
  classical
  unfold ambiguous ambiguity
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro i hi he
  exact (he.wide ht).not_ge ((u.final i hi).physical hD (by positivity) hg)

theorem physical_error (ht : Separated T) (hD : 2 ≤ D)
    (hg : g / ((2^m : ℕ) : ℝ) ≤ (2 : ℝ)^(D-2)) {a : ℕ} (ha : B.lo ≤ a ∧ a ≤ B.hi) :
    |estimate B (2^m) T u.cells a - (B.rank a : ℝ)| ≤ (B.width : ℝ) / ((2^m : ℕ) : ℝ) := by
  simpa only [u.physical_exact ht hD hg, Nat.cast_zero, add_zero, one_mul] using u.error ht ha

theorem weighted {A : Type} [Fintype A] {n : ℕ} {μ : ℝ} (w : A → ℝ) (cut : A → ℕ)
    (hn : 0 < n) (hμ : 0 < μ) (hg : 0 ≤ g) (hP : 0 < P) (hd : P ≤ D)
    (v : BlockDescription B m D (coord n μ w cut) g) :
    ∑ i, |w i| * (v.ambiguous (cut i) : ℝ) ^ P ≤ μ * g / n := by
  apply ambiguity_weight w cut _ v.cells hn hμ hg (q := ((2^m : ℕ) : ℝ))
    (by positivity) _ hP hd v.apart v.final
  rw [card_range]
  exact Nat.cast_le.mpr (Nat.sub_le _ _)

theorem selected {s : ℕ} (paths : List (List Bool))
    (h : paths.Sublist (forestPaths u.l u.r)) (hs : paths.length = s)
    (indices : ListCode.Lists s (2^m)) (offsets : Fin s → Offset D) :
    ∃ x : Description m s D, forestPaths x.left x.right = paths ∧
      x.indices = indices ∧ x.offsets = offsets :=
  describe u.l u.r u.left_rule u.right_rule (u.count.le.trans (Nat.sub_le _ _))
    paths h hs indices offsets

end BlockDescription
section Interaction

open Classical
variable {A J : Type} [Fintype A] [Fintype J] {n m P D : ℕ} {μ g : ℝ}
  (w : A → ℝ) (cut : A → ℕ)

/-- At a tied anchor every occurrence contributes, including both query
ends when their positions coincide. -/
theorem incidence_mass (hn : 0 < n) (hμ : 0 < μ) (B : Marks.Block) :
    (∑ i, if B.lo ≤ cut i ∧ cut i ≤ B.hi then |w i| else 0) ≤
      μ / n * (coord n μ w cut (B.hi+1) - coord n μ w cut B.lo) := by
  have he : (∑ i, if B.lo ≤ cut i ∧ cut i ≤ B.hi then |w i| else 0) =
      Grid.massBelow w cut (B.hi+1) - Grid.massBelow w cut B.lo := by
    unfold Grid.massBelow
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have := B.nonempty
    split_ifs <;> first | omega | ring
  rw [he, ← increment, mul_add]
  have hl : (B.lo : ℝ) ≤ ((B.hi+1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (B.nonempty.trans (Nat.le_succ _))
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
  exact le_of_eq (by field_simp)

/-- A list of at most two source blocks with a common grid. The hypotheses
on the error are pointwise. The constructor derives all three aggregate
bounds of an interaction from the actual cells and headers. -/
def from_blocks (hn : 0 < n) (hμ : 0 < μ) (hg : 0 ≤ g) (hP : 0 < P) (hd : P ≤ D)
    (hj : Fintype.card J ≤ 2) (B : J → Marks.Block)
    (v : ∀ j, BlockDescription (B j) m D (coord n μ w cut) g)
    (l r : J → Cell)
    (hl : ∀ j, (l j).Contains (coord n μ w cut (B j).lo))
    (hr : ∀ j, (r j).Contains (coord n μ w cut ((B j).hi+1)))
    (hw : ∀ j, (l j).width ≤ max 1 (g / ((2^m : ℕ) : ℝ)^D) ∧
      (r j).width ≤ max 1 (g / ((2^m : ℕ) : ℝ)^D))
    (hspan : g ≤ 2 * ∑ j, (coord n μ w cut ((B j).hi+1) - coord n μ w cut (B j).lo))
    (e : J → A → ℝ) (he : ∀ j i, 0 ≤ e j i ∧ e j i ≤ 1)
    (hgood : ∀ j i, (B j).lo ≤ cut i ∧ cut i ≤ (B j).hi →
      Certified (coord n μ w cut) (l j) (r j) (cut i) →
      e j i ≤ 2 * (2 + ((v j).ambiguous (cut i) : ℝ)) / ((2^m : ℕ) : ℝ)) :
    Interaction (J × A) P (((2^m : ℕ) : ℝ)⁻¹)
      (μ / n * ∑ j, (coord n μ w cut ((B j).hi+1) - coord n μ w cut (B j).lo)) := by
  let T := coord n μ w cut
  let q : ℝ := ((2^m : ℕ) : ℝ)
  let H := ∑ j, (T ((B j).hi+1) - T (B j).lo)
  let active (j : J) (i : A) := (B j).lo ≤ cut i ∧ cut i ≤ (B j).hi
  let ok (j : J) (i : A) := Certified T (l j) (r j) (cut i)
  have hc : (Fintype.card J : ℝ) ≤ 2 := by exact_mod_cast hj
  have hq : (1 : ℝ) ≤ q := by unfold q; exact_mod_cast Nat.two_pow_pos m
  have hq' := zero_lt_one.trans_le hq
  have ht : (Fintype.card J : ℝ) * g ≤ 4 * H := by
    have := mul_le_mul_of_nonneg_right hc hg
    change g ≤ 2 * H at hspan
    linarith
  refine ⟨fun x => if active x.1 x.2 then |w x.2| else 0,
    fun x => if active x.1 x.2 then e x.1 x.2 else 0,
    fun x => (v x.1).ambiguous (cut x.2), fun x => decide (¬ ok x.1 x.2),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; split <;> simp [abs_nonneg]
  · intro x; split <;> first | exact (he _ _).1 | exact le_rfl
  · intro x; exact Nat.cast_nonneg _
  · rintro ⟨j,i⟩
    simp only [decide_eq_true_eq]
    split
    · split <;> first | exact (he _ _).2 | exact zero_le_one
    · rename_i h
      split
      · rename_i h'
        rw [← div_eq_mul_inv]
        exact hgood j i h' (not_not.mp h)
      · positivity
  · rw [Fintype.sum_prod_type, mul_sum]
    exact sum_le_sum fun j _ => incidence_mass w cut hn hμ (B j)
  · rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : J, μ * g / n := by
        apply sum_le_sum
        intro j _
        apply le_trans _ (BlockDescription.weighted w cut hn hμ hg hP hd (v j))
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only; split <;> first | exact le_rfl | exact abs_nonneg _
      _ = μ / n * (Fintype.card J * g) := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ μ / n * (4 * H) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by change _ = 4 * (μ / n * H); ring
  · rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : J, 2 * μ * g / (n * q ^ P) := by
        apply sum_le_sum
        intro j _
        refine le_trans (sum_le_sum ?_) (lost_weight w cut hn hμ hg hq hd
          (hl j) (hr j) (hw j).1 (hw j).2)
        intro i _
        change (if decide (¬ ok j i) then if active j i then |w i| else 0 else 0) ≤
          if active j i ∧ ¬ ok j i then |w i| else 0
        simp only [decide_eq_true_eq]
        split_ifs <;> first | exact le_rfl | exact abs_nonneg _ | tauto
      _ = 2 * (μ / n) * (Fintype.card J * g) * (q⁻¹)^P := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_pow]
        ring
      _ ≤ 2 * (μ / n) * (4 * H) * (q⁻¹)^P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
      _ = _ := by change _ = 8 * (μ / n * H) * (q⁻¹)^P; ring

end Interaction
end
end IntervalSums.Anchor
