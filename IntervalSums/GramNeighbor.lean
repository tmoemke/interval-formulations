/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramMasks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing whether a given endpoint can serve as the neighbor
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

open Upper.NamedKey.PatternRoles

variable (u : Fin (n+1)) (d : Fin (Full.cap m)) (b : Bool)

def sameTest : Test Tuple :=
  test (blockAt id t h (fun l r (_ : Fin (2^0)) => if l ≤ u.val ∧ u.val ≤ r then 1 else 0))

def neighborTest : Test Tuple :=
  let a := test (readAt id u h (fun z : Fin (2^Full.cap m) =>
    if z.val % 2^d.val = residue d.val (!b) then 1 else 0))
  let c := test (readAt id t h (fun z : Fin (2^Full.cap m) =>
    if d.val/2 < m ∧ Shift.Records H h (Full.cap m) (z.val * 2^h) b d.val then 1 else 0))
  a.both (c.both (sameTest u (min (h+d.val) (H+1)) t))

include hx hr hh

theorem same_value :
    (sameTest t h u).eval y = if R.index h u = R.index h t then 1 else 0 :=
  sameAt_value _ t h hx hr (TurnRead.carries k) (Nat.zero_le _) hh u

open Classical in
theorem neighbor_value (hk : Full.cap m ≤ k) :
    (neighborTest t h u d b).eval y =
      if 0 < d.val ∧ d.val / 2 < m ∧
        (if b then R.index h t + 1 = R.index h u else R.index h u + 1 = R.index h t) ∧
        d = lookup H m h (Turns.memory _ (R.index h t)) b then 1 else 0 := by
  rw [neighborTest,Test.eval_both,Test.eval_both,same_value u _ hx hr (min_le_right _ _) t]
  unfold Test.eval test
  dsimp only
  rw [readAt_value _ _ _ _ (TurnRead.carries k) hk hh hx,
      readAt_value _ _ _ _ (TurnRead.carries k) hk hh hx,hr,hr]
  simp only [RankData.index,local_record,Turns.suffix d.isLt.le,adjacent_lookup_iff d b,
    ite_mul,one_mul,zero_mul]
  have hi : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (if p then (if q then (1:ℚ) else 0) else 0) = if p ∧ q then 1 else 0 := by
    intro p q _ _
    split_ifs <;> first | rfl | tauto
  rw [hi,hi]
  apply if_congr _ rfl rfl
  refine and_congr_right fun _ => and_congr_right fun hp => ?_
  rw [min_eq_left hp.2.2.2.1,pow_add,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]

end IntervalSums.Signed.Gram.Literal

