/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorCells
public import IntervalSums.AnchorSublist

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Construction of a coarse tree and its local refinements

The recursion uses the binary exponent of the current width as fuel.
A split divides the actual set of mark indices by the midpoint, so tied
marks always go together. Local refinement changes final cells without
adding nodes to the stored shape.
-/

namespace IntervalSums.Anchor.Subdivision
open Finset
noncomputable section
open Classical

variable {J : Type} {s : Finset J} {c : Cell} {z : J → ℝ} {D m L d f : ℕ} {g : ℝ}

def left (c : Cell) : Cell := ⟨c.lo, c.width / 2, div_nonneg c.nonneg (by norm_num)⟩
def right (c : Cell) : Cell := ⟨c.lo + c.width / 2, c.width / 2, div_nonneg c.nonneg (by norm_num)⟩

def takeLeft (z : J → ℝ) (c : Cell) (i : J) := z i < (right c).lo

def Lset (s : Finset J) (z : J → ℝ) (c : Cell) := s.filter (takeLeft z c)
def Rset (s : Finset J) (z : J → ℝ) (c : Cell) := s.filter fun i => ¬ takeLeft z c i

def merge (z : J → ℝ) (c : Cell) (a b : J → Cell) (i : J) :=
  if takeLeft z c i then a i else b i

def need (D m d : ℕ) (g : ℝ) (s : Finset J) (c : Cell) : Prop :=
  s.Nonempty ∧ 1 < c.width ∧
  (d < m ∨ (D^4 < s.card ∧ g < c.width * 2^m * (s.card : ℝ)^(D-1)))

def levels (D L f : ℕ) (s : Finset J) : ℕ := if s.card ≤ D^4 then min f L else 0

def refineCell (c : Cell) (k : ℕ) (x : ℝ) : Cell :=
  let u := c.width / 2^k
  ⟨Grid.rounded c.lo u x, u, div_nonneg c.nonneg (by positivity)⟩

/-- Exact recursive rule for the stored shape and the final assignments. -/
inductive Builds (z : J → ℝ) (D m L : ℕ) (g : ℝ) :
    ℕ → ℕ → Finset J → Cell → Shape → (J → Cell) → Prop
  | leaf {d f : ℕ} {s : Finset J} {c : Cell} (h : ¬ need D m d g s c) :
      Builds z D m L g d f s c (.leaf s.card)
        (fun i => refineCell c (levels D L f s) (z i))
  | fork {d f : ℕ} {s : Finset J} {c : Cell} {x y : Shape} {a b : J → Cell} (h : need D m d g s c)
      (hl : Builds z D m L g (d+1) f (Lset s z c) (left c) x a)
      (hr : Builds z D m L g (d+1) f (Rset s z c) (right c) y b) :
      Builds z D m L g d (f+1) s c (.fork x y) (merge z c a b)

theorem build (z : J → ℝ) (D m L d : ℕ) (g : ℝ) (s : Finset J) (c : Cell)
    (hf : c.width = 2^f) : ∃ x K, Builds z D m L g d f s c x K := by
  induction f generalizing d s c with
  | zero =>
    exact ⟨_, _, .leaf (fun h => h.2.1.ne (by rw [hf, pow_zero]))⟩
  | succ f ih =>
    by_cases h : need D m d g s c
    · obtain ⟨x, a, hl⟩ := ih (d+1) (Lset s z c) (left c) (by simp [left, hf, pow_succ])
      obtain ⟨y, b, hr⟩ := ih (d+1) (Rset s z c) (right c) (by simp [right, hf, pow_succ])
      exact ⟨_, _, .fork h hl hr⟩
    · exact ⟨_, _, .leaf h⟩

variable {x : Shape} {K : J → Cell}

theorem Builds.marks (h : Builds z D m L g d f s c x K) : x.marks = s.card := by
  induction h with
  | leaf => rfl
  | fork _ _ _ hl hr =>
    rw [Shape.marks, hl, hr]
    exact card_filter_add_card_filter_not _

theorem Builds.allowed (h : Builds z D m L g d f s c x K)
    (hf : c.width = 2^f) (hg : g = c.width * 2^d) : Shape.Allowed m D d x := by
  induction h with
  | leaf => exact trivial
  | @fork d f s c x y a b h hl hr ih ih' =>
    have h₁ : (left c).width = 2^f := by simp [left, hf, pow_succ]
    have h₂ : g = (left c).width * 2^(d+1) := by rw [hg, pow_succ]; unfold left; dsimp; ring
    refine ⟨?_, ih h₁ h₂, ih' h₁ h₂⟩
    intro j he
    rw [hl.marks, hr.marks]
    have hc : (Lset s z c).card + (Rset s z c).card = s.card := card_filter_add_card_filter_not _
    rw [hc]
    obtain ⟨ht, hu⟩ := h.2.2.resolve_left (by omega)
    rw [hg, he, pow_add, ← mul_assoc] at hu
    have hh := lt_of_mul_lt_mul_left hu (mul_nonneg c.nonneg (by positivity))
    exact ⟨ht, by exact_mod_cast hh⟩

structure Valid (z : J → ℝ) (D m : ℕ) (g : ℝ) (s : Finset J) (c : Cell)
    (K : J → Cell) : Prop where
  placed : ∀ i ∈ s, (K i).Contains (z i)
  inside : ∀ i ∈ s, c.lo ≤ (K i).lo ∧ (K i).lo + (K i).width ≤ c.lo + c.width
  apart : Partitioned s K
  final : ∀ i ∈ s, Final D g (2^m) (multiplicity s K i) (K i)

theorem grid_index {k : ℕ} (hw : 0 < c.width) {x : ℝ} (hx : c.Contains x) :
    Grid.cell c.lo (c.width / 2^k) x < 2^k := by
  have ht : 0 < c.width / 2^k := by positivity
  rw [Grid.cell, Nat.floor_lt (div_nonneg (sub_nonneg.mpr hx.1) ht.le),
    div_lt_iff₀ ht, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  linarith [hx.2]

theorem grid_inside (k : ℕ) (hw : 0 < c.width) {x : ℝ} (hx : c.Contains x) :
    c.lo ≤ (refineCell c k x).lo ∧
    (refineCell c k x).lo + (refineCell c k x).width ≤ c.lo + c.width := by
  let u := c.width / 2^k
  have hu : 0 < u := by unfold u; positivity
  have hn : (Grid.cell c.lo u x : ℝ) + 1 ≤ (2 : ℝ)^k := by
    exact_mod_cast (show Grid.cell c.lo u x + 1 ≤ 2^k from grid_index hw hx)
  have he : (2 : ℝ)^k * u = c.width := mul_div_cancel₀ _ (by positivity)
  have hh := mul_le_mul_of_nonneg_right hn hu.le
  rw [he] at hh
  change c.lo ≤ c.lo + (Grid.cell c.lo u x : ℝ) * u ∧
    c.lo + (Grid.cell c.lo u x : ℝ) * u + u ≤ c.lo + c.width
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith

theorem grid_apart (k : ℕ) (z : J → ℝ) (s : Finset J) (c : Cell) :
    Partitioned s (fun i => refineCell c k (z i)) := by
  intro i _ j _
  let u := c.width / 2^k
  have hu : 0 ≤ u := div_nonneg c.nonneg (by positivity)
  have hh {x y : ℝ} (hlt : Grid.cell c.lo u x < Grid.cell c.lo u y) :
      (refineCell c k x).lo + (refineCell c k x).width ≤ (refineCell c k y).lo := by
    have ht : (Grid.cell c.lo u x : ℝ) + 1 ≤ Grid.cell c.lo u y := by exact_mod_cast hlt
    change c.lo + (Grid.cell c.lo u x : ℝ)*u + u ≤ c.lo + (Grid.cell c.lo u y : ℝ)*u
    linarith [mul_le_mul_of_nonneg_right ht hu]
  rcases lt_trichotomy (Grid.cell c.lo u (z i)) (Grid.cell c.lo u (z j)) with h|h|h
  · exact Or.inr (Or.inl (hh h))
  · left
    unfold u at h
    simp [refineCell, Grid.rounded, h]
  · exact Or.inr (Or.inr (hh h))

theorem valid_leaf (hz : ∀ i ∈ s, c.Contains (z i)) (hf : c.width = 2^f)
    (hg : g = c.width * 2^d) (hL : ((D : ℝ)^4)^D ≤ (2 : ℝ)^L)
    (hn : ¬ need D m d g s c) :
    Valid z D m g s c (fun i => refineCell c (levels D L f s) (z i)) := by
  let k := levels D L f s
  let K := fun i => refineCell c k (z i)
  have hw : 0 < c.width := by rw [hf]; positivity
  have hp (i) (hi : i ∈ s) : (K i).Contains (z i) :=
    Grid.cell_bounds (hz i hi).1 (by positivity : 0 < c.width / 2^k)
  refine ⟨hp, fun i hi => grid_inside _ hw (hz i hi), grid_apart k z s c, ?_⟩
  intro i hi hwide
  change 1 < c.width / 2^k at hwide
  have hk : k < f := by
    rw [hf, one_lt_div (by positivity)] at hwide
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hwide
  have hu : 1 < c.width := by
    rw [hf]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hd : m ≤ d := le_of_not_gt fun h => hn ⟨⟨i, hi⟩, hu, Or.inl h⟩
  have hbase : c.width * 2^m ≤ g := by
    rw [hg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd) hw.le
  by_cases ht : s.card ≤ D^4
  · have he : k = L := by
      have hh : k = min f L := if_pos ht
      omega
    right
    refine ⟨(card_filter_le _ _).trans ht, ?_⟩
    change c.width / 2^k * 2^m * ((D : ℝ)^4)^D ≤ g
    rw [he]
    refine le_trans (mul_le_mul_of_nonneg_left hL (by positivity)) ?_
    rw [mul_right_comm, div_mul_cancel₀ _ (by positivity)]
    exact hbase
  · have he : k = 0 := if_neg ht
    have hh (j) (hj : j ∈ s) : K j = K i := by
      have hz0 (a) (ha : a ∈ s) : Grid.cell c.lo (c.width / 2^0) (z a) = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (grid_index (k := 0) hw (hz a ha)))
      simp only [K, refineCell, Grid.rounded, he, hz0 _ hj, hz0 _ hi]
    have hm : multiplicity s K i = s.card :=
      congrArg Finset.card (filter_true_of_mem hh)
    left
    change D ^ 4 < multiplicity s K i ∧
      c.width / 2^k * 2^m * (multiplicity s K i : ℝ)^(D-1) ≤ g
    rw [hm, he, pow_zero, div_one]
    exact ⟨lt_of_not_ge ht, le_of_not_gt fun h => hn
      ⟨⟨i, hi⟩, hu, Or.inr ⟨lt_of_not_ge ht, h⟩⟩⟩

theorem valid_fork {a b : J → Cell}
    (hl : Valid z D m g (Lset s z c) (left c) a)
    (hr : Valid z D m g (Rset s z c) (right c) b) :
    Valid z D m g s c (merge z c a b) := by
  let F := merge z c a b
  have he (i) (hi : i ∈ Lset s z c) : F i = a i := if_pos (mem_filter.mp hi).2
  have hf (i) (hi : i ∈ Rset s z c) : F i = b i := if_neg (mem_filter.mp hi).2
  have cases' (i) (hi : i ∈ s) : i ∈ Lset s z c ∨ i ∈ Rset s z c := by
    by_cases h : takeLeft z c i
    · exact Or.inl (mem_filter.mpr ⟨hi,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hi,h⟩)
  have hcross (i) (hi : i ∈ Lset s z c) (j) (hj : j ∈ Rset s z c) :
      (F i).lo + (F i).width ≤ (F j).lo := by
    rw [he i hi, hf j hj]
    exact (hl.inside i hi).2.trans (hr.inside j hj).1
  have hne (i) (hi : i ∈ Lset s z c) (j) (hj : j ∈ Rset s z c) : F i ≠ F j := by
    intro h
    have hh := hcross i hi j hj
    rw [← h, he i hi] at hh
    exact (hl.placed i hi).2.not_ge (hh.trans (hl.placed i hi).1)
  change Valid z D m g s c F
  constructor
  · intro i hi
    rcases cases' i hi with hh | hh
    · rw [he i hh]; exact hl.placed i hh
    · rw [hf i hh]; exact hr.placed i hh
  · intro i hi
    rcases cases' i hi with hh | hh
    · rw [he i hh]
      have h := hl.inside i hh
      simp only [left] at h
      exact ⟨h.1, by linarith [h.2, c.nonneg]⟩
    · rw [hf i hh]
      have h := hr.inside i hh
      simp only [right] at h
      constructor <;> linarith [h.1, h.2, c.nonneg]
  · intro i hi j hj
    rcases cases' i hi with hi | hi <;> rcases cases' j hj with hj | hj
    · rw [he i hi, he j hj]; exact hl.apart i hi j hj
    · exact Or.inr (Or.inl (hcross i hi j hj))
    · exact Or.inr (Or.inr (hcross j hj i hi))
    · rw [hf i hi, hf j hj]; exact hr.apart i hi j hj
  · intro i hi
    rcases cases' i hi with hi | hi
    · have hmi : multiplicity s F i = multiplicity (Lset s z c) a i := by
        apply congrArg Finset.card
        ext j
        rw [mem_filter, mem_filter]
        constructor
        · rintro ⟨hj, hj'⟩
          rcases cases' j hj with hj | hj
          · exact ⟨hj, by rwa [← he i hi, ← he j hj]⟩
          · exact (hne _ hi _ hj hj'.symm).elim
        · rintro ⟨hj, hj'⟩
          exact ⟨(mem_filter.mp hj).1, by rwa [he j hj, he i hi]⟩
      rw [hmi, he i hi]
      exact hl.final i hi
    · have hmi : multiplicity s F i = multiplicity (Rset s z c) b i := by
        apply congrArg Finset.card
        ext j
        rw [mem_filter, mem_filter]
        constructor
        · rintro ⟨hj, hj'⟩
          rcases cases' j hj with hj | hj
          · exact (hne _ hj _ hi hj').elim
          · exact ⟨hj, by rwa [← hf i hi, ← hf j hj]⟩
        · rintro ⟨hj, hj'⟩
          exact ⟨(mem_filter.mp hj).1, by rwa [hf j hj, hf i hi]⟩
      rw [hmi, hf i hi]
      exact hr.final i hi

theorem Builds.valid (h : Builds z D m L g d f s c x K)
    (hz : ∀ i ∈ s, c.Contains (z i)) (hf : c.width = 2^f)
    (hg : g = c.width * 2^d) (hL : ((D : ℝ)^4)^D ≤ (2 : ℝ)^L) :
    Valid z D m g s c K := by
  induction h with
  | leaf h => exact valid_leaf hz hf hg hL h
  | @fork d f s c x y a b _ _ _ ih ih' =>
    have h₁ : (left c).width = 2^f := by simp [left, hf, pow_succ]
    have h₂ : g = (left c).width * 2^(d+1) := by rw [hg, pow_succ]; unfold left; dsimp; ring
    apply valid_fork
    · apply ih _ h₁ h₂
      intro i hi
      obtain ⟨ha, hb⟩ := mem_filter.mp hi
      exact ⟨(hz i ha).1, hb⟩
    · apply ih' _ h₁ h₂
      intro i hi
      obtain ⟨ha, hb⟩ := mem_filter.mp hi
      refine ⟨le_of_not_gt hb, ?_⟩
      simp only [right]
      linarith [(hz i ha).2]

/-- The two consecutive roots of width g are sufficient, including marks
on the boundary between the roots. The original subdivision validates
the hypotheses for both the selected-path encoding and the energy estimate. -/
theorem two_roots (D m L f : ℕ) {o : ℝ} (ho : 0 ≤ o)
    (hz : ∀ i ∈ s, o ≤ z i ∧ z i - o ≤ g) (hf : g = 2^f)
    (hL : ((D : ℝ)^4)^D ≤ (2 : ℝ)^L) :
    let c : Cell := ⟨Grid.origin g o, 2*g, by rw [hf]; positivity⟩
    ∃ (l r : Shape) (K : J → Cell),
      l.marks + r.marks = s.card ∧
      Shape.Allowed m D 0 l ∧ Shape.Allowed m D 0 r ∧ Valid z D m g s c K := by
  intro c
  have hg : 0 < g := by rw [hf]; positivity
  have hw : (left c).width = g := by unfold c left; dsimp; ring
  have hw' : (left c).width = 2^f := hw.trans hf
  have he : g = (left c).width * 2^0 := by rw [hw, pow_zero, mul_one]
  have ha (i) (hi : i ∈ s) : c.Contains (z i) := by
    obtain ⟨h₁, h₂⟩ := Grid.origin_bounds ho hg
    refine ⟨h₁.trans (hz i hi).1, ?_⟩
    unfold c
    dsimp
    linarith [(hz i hi).2]
  obtain ⟨l, a, hl⟩ := build z D m L 0 g (Lset s z c) (left c) hw'
  obtain ⟨r, b, hr⟩ := build z D m L 0 g (Rset s z c) (right c) hw'
  refine ⟨l, r, merge z c a b, ?_, hl.allowed hw' he, hr.allowed hw' he,
    valid_fork (hl.valid ?_ hw' he hL) (hr.valid ?_ hw' he hL)⟩
  · rw [hl.marks, hr.marks]
    exact card_filter_add_card_filter_not _
  · intro i hi
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
    exact ⟨(ha i h₁).1, h₂⟩
  · intro i hi
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
    refine ⟨le_of_not_gt h₂, ?_⟩
    simp only [right]
    linarith [(ha i h₁).2]

end
end IntervalSums.Anchor.Subdivision
