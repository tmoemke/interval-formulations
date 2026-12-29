/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EndpointMode
public import IntervalSums.UniformCoverSeed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact physical endpoints at full resolution

In physical coordinates the common span is at most the number of cuts.
At positive resolution, the mesh is one and both offsets of the full
cover fit in the two boundary fields of the existing short header.
-/
namespace IntervalSums.TurnRead.Physical.Direct.Site
open Finset Classical Upper Upper.Uniform Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m : ℕ} {I : Type} [Fintype I] (G : Site n H m)
    (D : Heights n I H) (M : ℕ) (R : RankData n H)

theorem span_bounds (hg : G.Realized R) (ht : ∀ t, D.T G.h.val t = t) :
    1 ≤ G.span D ∧ G.span D ≤ (n:ℝ)+1 := by
  have hl : G.lo.val ≤ G.hi.val := by
    rw [← hg.1,← hg.2.1]
    exact (R.block _ _).nonempty
  have hh : (G.hi.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ G.hi.isLt
  have hr : (G.right.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ G.right.isLt
  simp only [span,ht,Nat.cast_add,Nat.cast_one]
  refine ⟨le_trans ?_ (le_max_left ..),max_le ?_ ?_⟩
  · linarith [Nat.cast_le (α := ℝ) |>.mpr hl]
  · linarith [Nat.cast_nonneg (α := ℝ) G.lo.val]
  linarith [Nat.cast_nonneg (α := ℝ) G.left.val]

theorem span_grid (ht : ∀ t, D.T G.h.val t = t) :
    Grid.width (G.span D) =
      coverWidth G.lo.val (G.hi.val+1) G.left.val (G.right.val+1) := by
  simp only [span,coverWidth,ht]

theorem resolution_bound (hd : G.d.val/2 < m) :
    (2:ℝ)^(M+m+5) ≤ (Full.resolution m G.d.val:ℝ)^(Upper.D M G.d.val) := by
  simp only [Full.resolution,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have he := Nat.mul_le_mul_right (Upper.D M G.d.val - 1) (show 1 ≤ m - G.d.val/2 by omega)
  rw [Nat.one_mul] at he
  have ha : 1 ≤ Upper.D M G.d.val := by unfold Upper.D; omega
  have hb : (m - G.d.val/2) * (Upper.D M G.d.val - 1) + (m - G.d.val/2) =
      (m - G.d.val/2) * Upper.D M G.d.val := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha]
  unfold Upper.D at *
  omega

theorem mesh_fit (hg : G.Realized R) (ht : ∀ t, D.T G.h.val t = t)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hd : G.d.val/2 < m) :
    ShortHeader.mesh M (G.d,0,0) (Grid.width (G.span D)) = 1 ∧
    2 * Grid.width (G.span D) < (2:ℝ)^ShortHeader.budget m M := by
  obtain ⟨hl,hh⟩ := G.span_bounds D R hg ht
  have he := Grid.width_le hl
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : (n:ℝ) ≤ (2:ℝ)^(M+m) := by
    rw [pow_add]
    exact (div_le_iff₀ (by positivity)).mp hu
  have hz : 2 * Grid.width (G.span D) < (2:ℝ)^(M+m+5) := by
    rw [pow_add]
    linarith
  constructor
  · refine max_eq_left ((div_le_iff₀ ?_).mpr ?_)
    · exact lt_of_lt_of_le (by positivity) (G.resolution_bound M hd)
    rw [one_mul]
    exact le_trans (by linarith [Grid.width_pos (G.span D)]) (G.resolution_bound M hd)
  apply hz.trans_le
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  unfold ShortHeader.budget Full.cap
  nlinarith [Nat.zero_le (m*M)]

theorem visible (hg : G.Realized R) (ht : ∀ t, D.T G.h.val t = t)
    (hn : 0 < n) (hu : (n:ℝ)/(2:ℝ)^m ≤ 2^M) (hd : G.d.val/2 < m) :
    (G.view D M).first.lo = G.lo.val ∧
    (G.view D M).last.lo = ((G.hi.val+1:ℕ):ℝ) := by
  have he := (G.mesh_fit D M R hg ht hn hu hd).1
  let l := G.lo.val
  let u := G.hi.val+1
  let o := coverLo l u G.left.val (G.right.val+1)
  have ho : Grid.origin (Grid.width (G.span D)) l = (o:ℝ) := by
    rw [G.span_grid D ht]
    exact (coverLo_eq ..).symm
  have hl : o ≤ l := (cover_bounds ..).1
  have hr : l ≤ u := by
    unfold l u
    rw [← hg.1,← hg.2.1]
    exact Nat.le_succ_of_le (R.block _ _).nonempty
  have hx (x : ℕ) (hx : o ≤ x) : Grid.rounded o 1 x = x := by
    rw [Grid.rounded,Grid.cell,div_one,← Nat.cast_sub hx,Nat.floor_natCast,mul_one,
      ← Nat.cast_add,Nat.add_sub_of_le hx]
  simp only [view,ShortHeader.absolute,ShortHeader.boundary,ht,he]
  change Grid.rounded (Grid.origin (Grid.width (G.span D)) l) 1 l = l ∧
    Grid.rounded (Grid.origin (Grid.width (G.span D)) l) 1 u = u
  rw [ho]
  exact ⟨hx l hl,hx u (hl.trans hr)⟩

end
end IntervalSums.TurnRead.Physical.Direct.Site

