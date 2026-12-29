/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTestOps
public import IntervalSums.GramSite
public import IntervalSums.PacketSignedTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical spans and rank buckets at fixed addresses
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

def spanTest (s : Span n) : Test Tuple :=
  test (blockAt id t h (fun l r (_ : Fin (2^0)) =>
    if l = s.1.val ∧ r = s.2.val then 1 else 0))

def turnTest {l : ℕ} (u : Fin (2^l)) : Test Tuple :=
  test (readAt id t h (fun v => if v = u then 1 else 0))

def bucketTest (l w : ℕ) : Test Tuple :=
  test (readAt id t (h - min h l) (fun v : Fin (2^l) =>
    if v.val % 2^(min h l) * (2^l / 2^(min h l)) = w then 1 else 0))

theorem bucket_bits (l r : ℕ) :
    Target.bucket (2^l) h r =
      (Turns.memory l (r / 2^(h-min h l))).val % 2^(min h l) * (2^l / 2^(min h l)) := by
  have he := Target.bucket_split (Nat.pow_dvd_pow (2:ℕ) (min_le_right h l))
    (min_le_right h l) (h-min h l) r
  rw [Nat.sub_add_cancel (min_le_left h l)] at he
  have hz : Target.bucket (2^l / 2^(min h l)) (h-min h l) r = 0 := by
    rcases le_total h l with hl|hl
    · simp [min_eq_left hl,Target.bucket,Nat.mod_one]
    rw [min_eq_right hl,Nat.div_self (Nat.two_pow_pos _)]
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Target.bucket_lt (by decide) _ _))
  rw [he,hz,add_zero]
  rfl

include hx hr hh

theorem span_value (s : Span n) :
    (spanTest t h s).eval y = if ends R h (R.index h t) = s then 1 else 0 := by
  unfold spanTest Test.eval test
  dsimp only
  rw [blockAt_value _ _ _ _ hx hr (TurnRead.carries k) (Nat.zero_le _) hh]
  simp only [ends,Prod.ext_iff,Fin.ext_iff]

theorem turn_value {l : ℕ} (u : Fin (2^l)) (hl : l ≤ k) :
    (turnTest t h u).eval y = if Turns.memory l (R.index h t) = u then 1 else 0 := by
  unfold turnTest Test.eval test
  dsimp only
  rw [readAt_value _ _ _ _ (TurnRead.carries k) hl hh hx,hr]
  rfl

theorem bucket_value (l w : ℕ) (hl : l ≤ k) :
    (bucketTest t h l w).eval y = if Target.bucket (2^l) h (R.r t) = w then 1 else 0 := by
  unfold bucketTest Test.eval test
  dsimp only
  rw [readAt_value _ _ _ _ (TurnRead.carries k) hl ((Nat.sub_le _ _).trans hh) hx,
    hr,bucket_bits]

end IntervalSums.Signed.Gram.Literal

