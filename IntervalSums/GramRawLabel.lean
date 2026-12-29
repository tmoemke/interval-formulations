/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalCount
public import IntervalSums.GramTestOps
public import IntervalSums.PacketSignedTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing one raw count from the proposed physical spans
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram Flow.TreeGram.Automaton Upper.NamedKey.GridFit
  TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ)
    {R : RankData n H} {y : Flow.Tree (Decor P X δ H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i) (hh : h ≤ H+1)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

open Upper.NamedKey.ExpandedPositions

variable (u : Fin (n+1)) (T : ℕ → ℚ) (M : ℕ) (d : Fin (Full.cap m))
    (s v : Span n) (w : ℕ)

def depth := Raw.rootDepth T s.1.val (s.2.val+1) v.1.val (v.2.val+1)

def rawTest : Test Tuple :=
  test (Raw.machine t h (m-d.val/2) (depth T s v) (fun i => if i = w then 1 else 0)
    (Raw.rationalGate T s.1.val (s.2.val+1) v.1.val (v.2.val+1) d M t.val))

include hx hr hh in
theorem raw_value [Fintype I] (E : Heights n I H)
    (ht : ∀ i, (T i : ℝ) = E.T h i) (hm : m ≤ k)
    (hs : ends R h (R.index h t) = s) (hv : ends R h (R.index h u) = v) :
    (rawTest t h T M d s v w).eval y =
      if E.rawCount h (R.block h (R.index h t)) (R.block h (R.index h u)) d M t.val = w
        then 1 else 0 := by
  subst s v
  exact Raw.rational_count E h T ht (R.block h (R.index h t)) (R.block h (R.index h u))
    d M t.val t (fun i => if i = w then 1 else 0) hx hr hh ((Nat.sub_le _ _).trans hm)
    rfl rfl rfl rfl rfl

theorem raw_states :
    (rawTest (P:=P) (X:=X) (δ:=δ) (H:=H) (D:=D) (k:=k) t h T M d s v w).states ≤
      1 + 2^m * (((depth T s v + 2) * 2^(depth T s v+1) * (2^(2^m) * 2^(2^m))) * 3) := by
  refine (Raw.states (m-d.val/2) (depth T s v)).trans ?_
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m (d.val/2))
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  exact Nat.add_le_add_left (Nat.mul_le_mul hl (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hi)))) _

end IntervalSums.Signed.Gram.Literal

