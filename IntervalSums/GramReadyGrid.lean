/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The gate at a grid position

The target is the ancestor of the tuple's lower cut. The source is
either that ancestor or the bucket on the side specified by the pattern.
-/
namespace IntervalSums.Signed.Gram.PairRead
open Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions RankData

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (C : Cuts) (u : ℕ) (b : Fin 16)
    (d : Fin (Full.cap m)) (t : Fin (m+1))
    (missing : Bool) (p : ShortHeader.Tag m → ℕ → ℕ → Bool) (q : ℕ → ℕ → Bool)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def cut (C : Cuts) (n : ℕ) : Fin (n+1) :=
  ⟨min C.lo n,Nat.lt_succ_of_le (min_le_right ..)⟩

theorem index_eq (r : Cuts.Realized n H m u C) (a : ℕ) :
    r.X.index (u+a) (cut C n) = r.x / 2^a := by
  rw [r.X.index_add]
  have hl := (r.X.block u r.x).nonempty
  have hr := r.X.block_hi u r.x
  exact congrArg (· / 2^a) ((r.X.mem_block r.occ _).mp (by
    simp only [cut,r.cuts.left,min_eq_left (hl.trans hr)]
    exact ⟨le_rfl,hl⟩))

def heightTag (t : Fin (m+1)) : Fin (4 * Full.cap m + 1) :=
  ⟨2 * Full.cap m + t.val,by have := t.isLt; unfold Full.cap; omega⟩

def gridTag (a : Bool) : ShortHeader.Tag m := (d,heightTag t,if a then 1 else 0)

def gridTest : Test Tuple :=
  let z := paddedColors.symm b
  testAt (cut C n) (u+t.val) (Cuts.gridSide z) missing q (p (gridTag d t z.2))

private theorem side_iff (z : Pattern × Bool) (i j : ℕ) :
    Cuts.Nearby (Cuts.gridSide z) i j ↔ Cuts.indicates z.1 z.2 j i := by
  unfold Cuts.gridSide Cuts.indicates
  split <;> rfl

theorem grid_value (r : Cuts.Realized n H m u C) (l : Fin (m+1))
    {y : Flow.Tree Tuple} (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = r.X.r i) :
    (gridTest C u b d t missing p q).eval y =
      if ((Cuts.allBlocks r.cuts r.occ b ⟨d,.inr (.inr (t,l))⟩).map fun a =>
        p a.tag a.source.lo (a.source.hi+1) && q a.target.lo (a.target.hi+1)).getD missing
      then 1 else 0 := by
  let z := paddedColors.symm b
  let role : Role m := (t,z.1,l)
  have he : Cuts.allBlocks r.cuts r.occ b ⟨d,.inr (.inr (t,l))⟩ =
      Cuts.gridChoice r.cuts r.occ d t z :=
    Cuts.grid_kept Cuts.colors r.cuts (Cuts.grids r.cuts r.occ) b role d
  rw [he,gridTest,testAt_value _ _ _ _ _ _ hx hr,index_eq C u r,result,Cuts.gridChoice]
  refine congrArg (fun b : Bool => if b then (1:ℚ) else 0) ?_
  dsimp only
  split
  · next hh =>
    rw [(selected_eq _ _ _ _ _).mpr ⟨hh.choose_spec.1,(side_iff z _ _).mpr hh.choose_spec.2⟩]
    simp only [Option.map_some,Option.getD_some,passes]
    rw [Bool.and_comm]
    rfl
  next hh =>
    rw [(selected_none _ _ _ _).mpr (by
      rintro ⟨j,hj,hj'⟩
      exact hh ⟨j,hj,(side_iff z _ _).mp hj'⟩)]
    rfl

end IntervalSums.Signed.Gram.PairRead
