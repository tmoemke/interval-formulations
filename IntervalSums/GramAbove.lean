/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOrigin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a block at any absolute height

Above the root every occupied block contains all physical cuts. A mark
there can be read at the root after rescaling its index and clipping at
the last mark. This includes grids with more resolution than grammar
height, as well as equality at a rank threshold.
-/
namespace IntervalSums.RankData
open Finset
noncomputable section

variable {n H : ℕ} (R : RankData n H)

def clipped (H h d i : ℕ) := min (i*2^(h-(H+1))) (2^d)

theorem index_above {h : ℕ} (hh : H+1 ≤ h) (t : Fin (n+1)) :
    R.index h t = 0 :=
  Nat.div_eq_of_lt ((R.bound t).trans_le (Nat.pow_le_pow_right (by decide) hh))

theorem mark_clipped (h d i : ℕ) (hi : i ≤ 2^d) (r : Fin (n+1)) :
    ((R.block h (R.index h r)).mark (2^d) i) =
      (R.block (min h (H+1)) (R.index (min h (H+1)) r)).mark (2^d) (clipped H h d i) := by
  rcases le_total h (H+1) with hh|hh
  · rw [min_eq_left hh,clipped,Nat.sub_eq_zero_of_le hh,pow_zero,mul_one,min_eq_left hi]
  rw [min_eq_right hh]
  let M := (R.block h (R.index h r)).mark (2^d) i
  let L := (R.block (H+1) (R.index (H+1) r)).mark (2^d) (clipped H h d i)
  have he (t : Fin (n+1)) : M ≤ t.val ↔ L ≤ t.val := by
    have hc (j : ℕ) (hj : H+1 ≤ j) :=
      (R.mem_block (R.index_mem j r) t).mpr ((R.index_above hj t).trans (R.index_above hj r).symm)
    dsimp only [M,L]
    rw [Marks.Block.mark_le_iff _ (Nat.two_pow_pos _) (hc h hh),
      Marks.Block.mark_le_iff _ (Nat.two_pow_pos _) (hc _ le_rfl),
      R.block_width,R.block_width,R.block_origin,R.block_origin,
      R.block_rank (R.index_mem _ r),R.block_rank (R.index_mem _ r),
      R.index_above hh,R.index_above le_rfl,zero_mul,zero_mul,Nat.sub_zero,clipped,
      min_mul_of_nonneg _ _ (Nat.zero_le _),min_le_iff,mul_assoc,← pow_add,
      Nat.sub_add_cancel hh]
    exact (or_iff_left (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (R.bound t)
      (Nat.two_pow_pos d)))).symm
  have hm : M ≤ n+1 := ((R.block _ _).mark_bounds _ _).2.trans (Nat.succ_le_succ (R.block_hi _ _))
  have hl : L ≤ n+1 := ((R.block _ _).mark_bounds _ _).2.trans (Nat.succ_le_succ (R.block_hi _ _))
  change M = L
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact h.not_ge ((he ⟨M,h.trans_le hl⟩).mp le_rfl)
  exact h.not_ge ((he ⟨L,h.trans_le hm⟩).mpr le_rfl)

end
end IntervalSums.RankData

namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Flow.TreeGram.Automaton Decorated Comparison.Pivot.Band Anchor.Subdivision
noncomputable section

variable {m P n H E k : ℕ} {Ω S A I Z : Type} {j : Fin (Full.cap m)}
    {Y : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} (A₀ : Origin P Ω j)
    (x : Ω → Flow.Tree (Decor Y X δ H E (TurnRead.rules k))) (g : Ω → Prop)
    (R : Ω → RankData n H)
    (hx : ∀ ω, g ω → (grammar Y X δ H E (TurnRead.rules k)).Accepted (x ω))
    (hr : ∀ ω, g ω → ∀ i, TurnRead.rank (x ω) i = (R ω).r i)

include hx hr in
theorem readable_block (T : ℕ → ℝ) (r : Fin (n+1)) (h l o : ℕ)
    (hk : l+(m-j.val/2) ≤ k)
    (he : ∀ ω, g ω → ∃ i, i ∈ (R ω).occupied h ∧ i / 2^l = (R ω).index (h+l) r ∧
      i % 2^l = o ∧ A₀.z ω = coords ((R ω).block h i) (m-j.val/2) T) :
    Readable x g A₀ := by
  let a := m-j.val/2
  let d := l+a
  let y (i : ℕ) := o * 2^a + (i+1)
  apply readable_marks A₀ x g R hx hr T r (min (h+l) (H+1)) d
    (fun i => RankData.clipped H (h+l) d (y i)) (min_le_right ..) hk
    (fun _ _ => min_le_right ..)
  intro ω hω i hi
  obtain ⟨b,hb,hm,ho,hz⟩ := he ω hω
  have ha : i+1 ≤ 2^a := by rw [perfect_size] at hi; unfold a; omega
  have hy : y i ≤ 2^d :=
    child_index (ho ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) ha
  rw [← RankData.mark_clipped _ _ _ _ hy, hz]
  dsimp only [y,d,coords]
  rw [← ho,parent_mark (R ω) hm,IntervalSums.Route.position_eq (R ω) hb hm (Nat.two_pow_pos _) ha]

end
end IntervalSums.Upper.NamedKey.GridFit.Origin
