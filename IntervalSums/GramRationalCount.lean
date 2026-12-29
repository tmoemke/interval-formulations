/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness of the rational raw-label counter
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton Anchor Anchor.Subdivision
  Anchor.Subdivision.Slice Comparison.Pivot.Band Upper Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ}

variable [Fintype I] (E : Heights n I H) (h : ℕ)
    (T : ℕ → ℚ) (hT : ∀ i, (T i : ℝ) = E.T h i)
    (B C : Marks.Block) (d : Fin (Full.cap m)) (M x : ℕ)

include hT

theorem rational_count (t : Fin (n+1)) (F : ℕ → ℚ)
    {R : RankData n H} {y : Flow.Tree (Decor P X δ H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i) (hh : h ≤ H+1) (ha : m-d.val/2 ≤ k)
    {l u r s : ℕ} (hl : l = B.lo) (hu : u = B.hi+1) (hr' : r = C.lo) (hs : s = C.hi+1)
    (hb : B = R.block h (R.index h t)) :
    (machine t h (m-d.val/2) (rootDepth T l u r s) F
      (rationalGate T l u r s d M x)).value y = F (E.rawCount h B C d M x) := by
  subst l u r s B
  rw [rootDepth_eq E h T hT]
  let b₀ := R.block h (R.index h t)
  let V := E.rawView h b₀ C d M
  let G := rationalGate T b₀.lo (b₀.hi+1) C.lo (C.hi+1) d M x
  have he := machine_count (B:=Upper.D M d.val) (g:=Grid.width (E.rawSpan h b₀ C))
    (c:=(V.physical M).c) t h (m-d.val/2) V.common F G hx hr hh ha
    (E.T h) (E.separated h) (E.T h x) (E.rawWitness h b₀ C d M)
    (rationalGate_eq E h T hT b₀ C d M x)
  exact he

end IntervalSums.Signed.Gram.Raw
