/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalGate
public import IntervalSums.GramRawValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational parameters for a raw-label automaton

The source and target are specified by their lower and exclusive
upper physical cuts. Only the common dyadic width and the source
origin are required. The endpoint mesh does not enter the test.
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

def rootDepth (T : ℕ → ℚ) (l u r s : ℕ) :=
  Enumerate.dyadic (max (T u - T l) (T s - T r))

def rootCell (y : ℚ) (f : ℕ) : Rational.Cell :=
  ⟨(⌊y / 2^f⌋₊:ℚ)*2^f,2^(f+1),by positivity⟩

def rationalGate (T : ℕ → ℚ) (l u r s : ℕ) (d : Fin (Full.cap m)) (M x : ℕ)
    (w : Guess) (i j v : ℕ) :=
  let f := rootDepth T l u r s
  Rational.gate (Upper.D M d.val) (m-d.val/2) f (2^f) (rootCell (T l) f)
    w.1 w.2.1 w.2.2 (T x) i j (T v)

theorem rootCell_eq (y : ℚ) (f : ℕ) :
    (rootCell y f).real =
      (⟨Grid.origin (2^f) y,2^(f+1),by positivity⟩ : Anchor.Cell) := by
  simp only [rootCell,Rational.Cell.real,Grid.origin,← Scale.Rational.floor_cast]
  push_cast
  rfl

variable [Fintype I] (E : Heights n I H) (h : ℕ)
    (T : ℕ → ℚ) (hT : ∀ i, (T i : ℝ) = E.T h i)
    (B C : Marks.Block) (d : Fin (Full.cap m)) (M x : ℕ)

include hT

theorem rootDepth_eq :
    rootDepth T B.lo (B.hi+1) C.lo (C.hi+1) = Grid.exponent (E.rawSpan h B C) := by
  rw [rootDepth,Enumerate.dyadic_eq]
  simp [Heights.rawSpan, hT]

theorem rationalGate_eq (w : Guess) (i j v : ℕ) :
    rationalGate T B.lo (B.hi+1) C.lo (C.hi+1) d M x w i j v =
      Slice.gate (Upper.D M d.val) (m-d.val/2) (E.rawView h B C d M).common
        (Grid.width (E.rawSpan h B C)) ((E.rawView h B C d M).physical M).c
        w.1 w.2.1 w.2.2 (E.T h x) i j (E.T h v) := by
  simp only [rationalGate,Rational.gate_eq,rootDepth_eq E h T hT,rootCell_eq,hT]
  push_cast
  rfl

end IntervalSums.Signed.Gram.Raw
