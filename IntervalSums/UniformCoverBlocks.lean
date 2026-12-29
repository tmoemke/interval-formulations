/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCover
public import IntervalSums.RankArms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Overlap of the physical covers at one height

A cover containing a fixed cut determines a longer block, whose length
is at least half the dyadic width. At each scale there are ten possible
half-width cells for the left endpoint of this block. Distinct occupied
blocks of that length cannot start in the same one. Two choices of the
longer side and three orientations give the full bound.
-/
namespace IntervalSums.RankData
open Finset Classical Upper Upper.Uniform
noncomputable section

variable {n H : ℕ} (R : RankData n H) (h : ℕ)

def coverHit (t i j : ℕ) : Prop :=
  let B := R.block h i
  let C := R.block h j
  let g := coverWidth B.lo (B.hi+1) C.lo (C.hi+1)
  let o := Grid.origin g B.lo
  o ≤ t ∧ (t:ℝ) ≤ o + 2*g

private def length (i : ℕ) := ((R.block h i).hi+1 : ℝ) - (R.block h i).lo
private def longer (i j : ℕ) := decide (R.length h i < R.length h j)
private def large (i j : ℕ) := if R.longer h i j then j else i
private def scale (i j : ℕ) := Grid.exponent (R.length h (R.large h i j))
private def width (i j : ℕ) := Grid.width (R.length h (R.large h i j))

private theorem length_bounds (i : ℕ) :
    1 ≤ R.length h i ∧ R.length h i ≤ (n:ℝ)+1 := by
  have ha := Nat.cast_le (α := ℝ) |>.mpr (R.block h i).nonempty
  have hb := Nat.cast_le (α := ℝ) |>.mpr (R.block_hi h i)
  unfold length
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (R.block h i).lo]

private theorem large_length (i j : ℕ) :
    R.length h (R.large h i j) = max (R.length h i) (R.length h j) := by
  by_cases e : R.length h i < R.length h j
  · simp [large,longer,e,max_eq_right e.le]
  simp [large,longer,e,max_eq_left (le_of_not_gt e)]

private theorem scale_lt (i j : ℕ) : R.scale h i j < U₀ n := by
  have hw : (2:ℝ)^(R.scale h i j) ≤ 2*((n:ℝ)+1) :=
    (Grid.width_le (R.length_bounds h _).1).trans
      (mul_le_mul_of_nonneg_left (R.length_bounds h _).2 (by norm_num))
  have he : (n:ℝ)+2 ≤ (2:ℝ)^Nat.clog 2 (n+2) :=
    by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n+2)
  apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  rw [U₀,pow_add]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem hit_bounds {t i j : ℕ}
    (hi : i ∈ R.occupied h) (hj : j ∈ R.occupied h)
    (hp : i ≤ j+1 ∧ j ≤ i+1) (ht : R.coverHit h t i j) :
    (t:ℝ) - 3 * R.width h i j ≤ (R.block h (R.large h i j)).lo ∧
    ((R.block h (R.large h i j)).lo:ℝ) < (t:ℝ) + 2 * R.width h i j := by
  let g := R.width h i j
  have hw : coverWidth (R.block h i).lo ((R.block h i).hi+1)
      (R.block h j).lo ((R.block h j).hi+1) = g := by
    unfold coverWidth g width
    rw [R.large_length]
    simp only [length,Nat.cast_add,Nat.cast_one]
  unfold coverHit at ht
  dsimp only at ht
  rw [hw] at ht
  have hg : 0 < g := Grid.width_pos _
  obtain ⟨hl,hu⟩ := Grid.origin_bounds (Nat.cast_nonneg (α := ℝ) (R.block h i).lo) hg
  have hL : max (R.length h i) (R.length h j) ≤ g := by
    rw [← R.large_length]
    exact Grid.span_le_width _
  have hx : (R.block h j).lo ≤ ((R.block h i).lo:ℝ) + g ∧
      (R.block h i).lo ≤ ((R.block h j).lo:ℝ) + g := by
    have h₁ := (le_max_left _ _).trans hL
    have h₂ := (le_max_right _ _).trans hL
    unfold length at h₁ h₂
    rcases show i = j ∨ i+1 = j ∨ j+1 = i by omega with e|e|e
    · subst j
      constructor <;> linarith
    · subst j
      have he := congrArg (Nat.cast (R := ℝ)) (R.touch hi hj)
      push_cast at he
      constructor <;> linarith [Nat.cast_le (α := ℝ) |>.mpr (R.block h i).nonempty]
    subst i
    have he := congrArg (Nat.cast (R := ℝ)) (R.touch hj hi)
    push_cast at he
    constructor <;> linarith [Nat.cast_le (α := ℝ) |>.mpr (R.block h j).nonempty]
  change (t:ℝ) - 3 * g ≤ _ ∧ _ < (t:ℝ) + 2*g
  unfold large
  split <;> constructor <;> linarith

private def tile (t i j : ℕ) :=
  Grid.cell ((t:ℝ)-3*R.width h i j) (R.width h i j / 2)
    (R.block h (R.large h i j)).lo

private def key (t : ℕ) (p : ℕ × ℕ) :=
  (R.scale h p.1 p.2,R.tile h t p.1 p.2,R.longer h p.1 p.2,p.1+1-p.2)

private theorem tile_lt {t i j : ℕ}
    (hi : i ∈ R.occupied h) (hj : j ∈ R.occupied h)
    (hp : i ≤ j+1 ∧ j ≤ i+1) (ht : R.coverHit h t i j) :
    R.tile h t i j < 10 := by
  obtain ⟨hl,hu⟩ := R.hit_bounds h hi hj hp ht
  have hw : 0 < R.width h i j / 2 := div_pos (Grid.width_pos _) (by norm_num)
  apply (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hl) hw.le)).mpr
  rw [div_lt_iff₀ hw]
  push_cast
  linarith

private theorem occupied_large {i j : ℕ} (hi : i ∈ R.occupied h) (hj : j ∈ R.occupied h) :
    R.large h i j ∈ R.occupied h := by
  unfold large
  split <;> assumption

private theorem close {t i j : ℕ}
    (hi : i ∈ R.occupied h) (hj : j ∈ R.occupied h)
    (hp : i ≤ j+1 ∧ j ≤ i+1) (ht : R.coverHit h t i j) :
    let k := R.large h i j
    let x := ((t:ℝ)-3*R.width h i j) + R.tile h t i j * (R.width h i j / 2)
    x ≤ (R.block h k).lo ∧ ((R.block h k).lo:ℝ) < x + R.width h i j / 2 ∧
      R.width h i j / 2 ≤ (R.block h k).hi + 1 - ((R.block h k).lo:ℝ) := by
  have hw : 0 < R.width h i j / 2 := div_pos (Grid.width_pos _) (by norm_num)
  have he := Grid.cell_bounds (R.hit_bounds h hi hj hp ht).1 hw
  refine ⟨he.1,he.2,?_⟩
  change R.width h i j / 2 ≤ R.length h (R.large h i j)
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((Grid.width_le (R.length_bounds h _).1).trans_eq (mul_comm _ _))

private theorem key_inj {t i j a b : ℕ}
    (hi : i ∈ R.occupied h) (hj : j ∈ R.occupied h)
    (hp : i ≤ j+1 ∧ j ≤ i+1) (ht : R.coverHit h t i j)
    (ha : a ∈ R.occupied h) (hb : b ∈ R.occupied h)
    (hq : a ≤ b+1 ∧ b ≤ a+1) (hs : R.coverHit h t a b)
    (he : R.key h t (i,j) = R.key h t (a,b)) : (i,j) = (a,b) := by
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨hscl,hcell,hside,hd⟩ := he
  have hg : R.width h i j = R.width h a b :=
    congrArg (fun k : ℕ => (2:ℝ)^k) hscl
  have hk : R.large h i j = R.large h a b := by
    have hu := R.close h hi hj hp ht
    have hv := R.close h ha hb hq hs
    dsimp only at hu hv
    rw [hg,hcell] at hu
    by_contra hn
    rcases R.block_disjoint (R.occupied_large h hi hj) (R.occupied_large h ha hb) hn with h|h
    · have h' := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
      push_cast at h'
      linarith
    have h' := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
    push_cast at h'
    linarith
  unfold large at hk
  rw [hside] at hk
  split at hk <;> apply Prod.ext <;> dsimp only <;> omega

/-- Count ordered pairs, allowing the singleton and either neighbor. -/
theorem cover_pairs_le (t : ℕ) (s : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ s, p.1 ∈ R.occupied h ∧ p.2 ∈ R.occupied h ∧
      (p.1 ≤ p.2+1 ∧ p.2 ≤ p.1+1) ∧ R.coverHit h t p.1 p.2) :
    s.card ≤ 60 * U₀ n := by
  let T := range (U₀ n) ×ˢ range 10 ×ˢ (univ : Finset Bool) ×ˢ range 3
  have he : T.card = 60 * U₀ n := by
    simp [T]
    ring
  rw [← he]
  refine card_le_card_of_injOn (R.key h t) ?_ ?_
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj,hp,ht⟩ := hs (i,j) hij
    exact mem_product.mpr ⟨mem_range.mpr (R.scale_lt h i j),mem_product.mpr
      ⟨mem_range.mpr (R.tile_lt h hi hj hp ht),mem_product.mpr
        ⟨mem_univ _,mem_range.mpr (show i+1-j < 3 by dsimp only at hp; omega)⟩⟩⟩
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab e
  obtain ⟨hi,hj,hp,ht⟩ := hs (i,j) hij
  obtain ⟨ha,hb,hq,hs⟩ := hs (a,b) hab
  exact R.key_inj h hi hj hp ht ha hb hq hs e

/-- In particular, count each source only once even if two targets work. -/
theorem cover_sources_le (t : ℕ) :
    ((R.occupied h).filter (fun i => ∃ j ∈ R.occupied h,
      (i ≤ j+1 ∧ j ≤ i+1) ∧ R.coverHit h t i j)).card ≤ 60 * U₀ n := by
  let s := (R.occupied h ×ˢ R.occupied h).filter (fun p =>
    (p.1 ≤ p.2+1 ∧ p.2 ≤ p.1+1) ∧ R.coverHit h t p.1 p.2)
  have he : s.card ≤ 60 * U₀ n := by
    refine R.cover_pairs_le h t s fun p hp => ?_
    obtain ⟨hl,hu⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp hl).1,(mem_product.mp hl).2,hu⟩
  apply le_trans _ ((card_image_le (s := s) (f := Prod.fst)).trans he)
  refine card_le_card fun i hi => ?_
  obtain ⟨hi,j,hj,hij⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij⟩,rfl⟩

end
end IntervalSums.RankData

