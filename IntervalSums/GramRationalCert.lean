/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact rational test of endpoint certification

The absolute origin and the two boundary offsets are computed from
the source and target cuts. The mesh exponent is a truncated
difference, so it never exceeds the dyadic span exponent.
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Upper Upper.NamedKey.ExpandedPositions RankData

variable {m : ℕ}

def mesh (d : Fin (Full.cap m)) (M f : ℕ) : ℚ :=
  2 ^ (f - (m-d.val/2) * Upper.D M d.val)

theorem mesh_eq (d : Fin (Full.cap m)) (M f : ℕ) :
    (mesh d M f : ℝ) = ShortHeader.mesh M (d,0,0) (2^f) := by
  simp only [mesh, ShortHeader.mesh,Full.resolution,Nat.cast_pow,Nat.cast_ofNat,
    Rat.cast_pow,Rat.cast_ofNat,← pow_mul]
  let k := (m-d.val/2)*Upper.D M d.val
  change (2:ℝ)^(f-k) = max 1 ((2:ℝ)^f/2^k)
  by_cases hk : k ≤ f
  · have he : (2:ℝ)^(f-k) = (2:ℝ)^f / 2^k := by
      rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel hk]
    rw [← he,max_eq_right (one_le_pow₀ (by norm_num))]
  · have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge hk)
    rw [Nat.sub_eq_zero_of_le (by omega : f ≤ k),pow_zero,
      max_eq_left ((div_le_iff₀ (by positivity)).mpr (by simpa using ht))]

def boundary (o g v : ℚ) := o + (⌊(v-o)/g⌋₊:ℚ)*g

theorem boundary_eq (o g v : ℚ) : (boundary o g v : ℝ) = Grid.rounded o g v := by
  simp only [boundary,Grid.rounded,Grid.cell,← Scale.Rational.floor_cast]
  push_cast
  rfl

def certAt (T : ℕ → ℚ) (l u r s : ℕ) (d : Fin (Full.cap m)) (M x : ℕ) : Bool :=
  let f := rootDepth T l u r s
  let o := (rootCell (T l) f).lo
  let g := mesh d M f
  decide (boundary o g (T l) + g ≤ T (x+1) ∧ T x < boundary o g (T u))

variable {n H : ℕ} {I : Type} [Fintype I] (R : RankData n H)
    (E : Heights n I H) (h : ℕ) (T : ℕ → ℚ) (hT : ∀ i, (T i : ℝ) = E.T h i)
    (j : ℕ) (x : Fin (n+1)) (d : Fin (Full.cap m)) (M : ℕ)

include hT

theorem certAt_eq :
    let B := R.block h (R.index h x)
    let C := R.block h j
    certAt T B.lo (B.hi+1) C.lo (C.hi+1) d M x.val = true ↔
      TurnRead.Physical.certAt R E h j x d M := by
  intro B C
  have ho (y : ℚ) (f : ℕ) :
      ((rootCell y f).lo:ℝ) = Grid.origin (2^f) y :=
    congrArg Anchor.Cell.lo (rootCell_eq y f)
  unfold certAt TurnRead.Physical.certAt Cuts.certifies
  dsimp only
  rw [decide_eq_true_eq,← Rat.cast_le (K:=ℝ),← Rat.cast_lt (K:=ℝ),
    Rat.cast_add,boundary_eq,boundary_eq,ho,mesh_eq,rootDepth_eq E h T hT]
  simp only [hT,Option.some.injEq]
  constructor
  · intro hx; exact ⟨_,rfl,hx⟩
  · rintro ⟨_,rfl,hx⟩; exact hx

end IntervalSums.Signed.Gram.Raw
