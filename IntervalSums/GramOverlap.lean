/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramCandidate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the overlap allowance on the turn grammar
-/
namespace IntervalSums.Signed.Gram.Incidence
open Upper Upper.Uniform TurnRead.Physical.Direct Flow.TreeGram Flow.TreeGram.Automaton

def spanWidth (l u a b : ℕ) : ℚ := 2 ^ Enumerate.dyadic (max ((u:ℚ)-l) ((b:ℚ)-a))
def leftBound (l u a b : ℕ) : ℚ :=
  (⌊(l:ℚ) / spanWidth l u a b⌋₊:ℚ) * spanWidth l u a b

theorem spanWidth_eq (l u a b : ℕ) : (spanWidth l u a b : ℝ) = coverWidth l u a b := by
  simp [spanWidth,Enumerate.dyadic_eq,coverWidth,Grid.width]

theorem leftBound_eq (l u a b : ℕ) :
    (leftBound l u a b : ℝ) = Grid.origin (coverWidth l u a b) l := by
  simp [leftBound,Grid.origin,← Scale.Rational.floor_cast,spanWidth_eq]

def covers (l u a b t : ℕ) :=
  ⌊leftBound l u a b⌋₊ ≤ t ∧ t < ⌊leftBound l u a b + 2 * spanWidth l u a b⌋₊

instance (l u a b t : ℕ) : Decidable (covers l u a b t) := by
  unfold covers
  infer_instance

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (level : I → ℕ) (anchor : I × Bool → ℕ)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def used (G : Site n H m) (j : I × Bool) : ℚ :=
  if G.h.val = level j.1 ∧ covers G.lo.val (G.hi.val+1) G.left.val (G.right.val+1) (anchor j)
    then 1 else 0

def overlap (c : Site n H m ⊕ I × Bool) : Test Tuple :=
  match c with
  | .inl G => test (reader G id)
  | .inr j =>
    test ((sumOf (fun _ : Fin (60 * (Nat.clog 2 (n+2) + 10)) => constant (1:ℚ))).plus
      (sumOf fun G : Site n H m => (reader G id).scale (-(used level anchor G j))))

open NamedKey.ExpandedPositions

variable [Fintype I] (E : Heights n I H) (hl : ∀ i, level i = E.levels.height i)
    (ha : ∀ i, anchor i = E.anchor i)

omit [Fintype I] in
include hl ha in
theorem used_eq (G : Site n H m) (j : I × Bool) :
    (used level anchor G j : ℝ) = G.uses E j := by
  simp only [used,Site.uses,hl,ha,Site.covered,covers,coverLo,coverHi,
    ← Scale.Rational.floor_cast,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,leftBound_eq,
    spanWidth_eq,apply_ite (fun x : ℚ => (x : ℝ)),Rat.cast_zero,Rat.cast_one]
  split_ifs <;> rfl

omit [Fintype I] in
include hl ha in
theorem overlap_value {Ω : Type} (R : Ω → RankData n H) (ω : Ω)
    {y : Flow.Tree (Decor P X δ H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = (R ω).r i) (hk : Full.cap m ≤ k)
    (c : Site n H m ⊕ I × Bool) :
    ((overlap level anchor c).eval y : ℝ) = Site.coverRows m E R ω c := by
  cases c with
  | inl G => exact reader_value G id hx hr (TurnRead.carries k) hk
  | inr j =>
    simp [overlap,Test.eval,test,plus_value,sumOf_value,scale_value,
      reader_value _ id hx hr (TurnRead.carries k) hk,used_eq level anchor E hl ha,Site.coverRows,
      U₀,sub_eq_add_neg,mul_comm]

end IntervalSums.Signed.Gram.Incidence

