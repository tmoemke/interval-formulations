/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyAdjacent
public import IntervalSums.GramTestOps
public import IntervalSums.GramLocation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing one occupied bucket and a specified adjacent bucket

The absence branch has disjoint support from the two endpoint tests.
The first cost is six states, the second is twelve. A query above the
root always has exactly one occupied bucket and no neighbors.
-/
namespace IntervalSums.Signed.Gram.PairRead
open Flow.TreeGram Flow.TreeGram.Automaton RankData

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {n H D k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ)
    (side : Option Bool) (missing : Bool) (p q : ℕ → ℕ → Bool)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def pick (side : Option Bool) (i : ℕ) : Option ℕ :=
  match side with
  | none => some i
  | some true => some (i+1)
  | some false => if i = 0 then none else some (i-1)

theorem pick_eq (i j : ℕ) : pick side i = some j ↔ Cuts.Nearby side i j := by
  rcases side with _|(_|_) <;> simp only [pick,Cuts.Nearby,Option.some.injEq,
    Bool.false_eq_true,if_false,if_true] <;> first | omega | split <;> simp <;> omega

noncomputable def selected (R : RankData n H) (h : ℕ) (side : Option Bool) (i : ℕ) : Option ℕ :=
  (pick side i).filter fun j => decide (j ∈ R.occupied h)

theorem selected_eq (R : RankData n H) (i j : ℕ) :
    selected R h side i = some j ↔ j ∈ R.occupied h ∧ Cuts.Nearby side i j := by
  simp [selected,Option.filter_eq_some_iff,pick_eq,and_comm]

theorem selected_none (R : RankData n H) (i : ℕ) :
    selected R h side i = none ↔ ¬∃ j, j ∈ R.occupied h ∧ Cuts.Nearby side i j := by
  simp only [← selected_eq]
  cases selected R h side i <;> simp

def passes (p : ℕ → ℕ → Bool) (B : Marks.Block) := p B.lo (B.hi+1)

noncomputable def result (R : RankData n H) (h : ℕ) (side : Option Bool)
    (missing : Bool) (p q : ℕ → ℕ → Bool) (i : ℕ) :=
  ((selected R h side i).map fun j =>
    passes p (R.block h i) && passes q (R.block h j)).getD missing

def testAt : Test Tuple :=
  if h ≤ H+1 then
    match side with
    | none => test (blockAt id t h (fun l r (_ : Fin (2^0)) =>
        if p l (r+1) && q l (r+1) then 1 else 0))
    | some right =>
      let center := blockAt id t h (fun l r (_ : Fin (2^0)) => if p l (r+1) then 1 else 0)
      let other := (Adjacent.machine h t right false q).table
      let empty := (Adjacent.machine h t right missing (fun _ _ => false)).table
      test ((center.tensor other).plus empty)
  else Test.fixed (if (if side.isSome then missing else p 0 (n+1) && q 0 (n+1)) then 1 else 0)

local notation "run" => testAt (P := P) (X := X) (δ := δ) (H := H) (D := D) (k := k)

theorem testAt_states : (run t h side missing p q).states ≤ 2^5 := by
  unfold testAt
  split
  · cases side <;> simp [Test.states,test,Adjacent.State]
  rw [Test.states_fixed]
  decide

private theorem next_eq (R : RankData n H) (right : Bool) (i : ℕ) :
    Adjacent.next right missing (Adjacent.read R h missing q) i =
      ((selected R h (some right) i).map fun j => passes q (R.block h j)).getD missing := by
  cases right
  · by_cases hi : i = 0
    · simp [selected,Adjacent.next,pick,hi]
    by_cases hj : i-1 ∈ R.occupied h <;> simp [selected,Option.filter,Adjacent.next,pick,hi,hj,
      Adjacent.read,passes]
  by_cases hj : i+1 ∈ R.occupied h <;> simp [selected,Option.filter,Adjacent.next,pick,hj,Adjacent.read,passes]

private theorem beyond (R : RankData n H) (hh : ¬h ≤ H+1) :
    result R h side missing p q (R.index h t) =
      if side.isSome then missing else p 0 (n+1) && q 0 (n+1) := by
  have he (a : Fin (n+1)) : R.index h a = 0 :=
    Nat.div_eq_of_lt ((R.bound a).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht := R.index_mem h t
  rw [he] at ht
  have hl : (R.block h 0).lo = 0 :=
    Nat.eq_zero_of_le_zero (((R.mem_block ht 0).mpr (he _)).1)
  have hu : (R.block h 0).hi = n := le_antisymm (R.block_hi _ _)
    (((R.mem_block ht (Fin.last n)).mpr (he _)).2)
  have ha : 1 ∉ R.occupied h := by
    intro hi
    obtain ⟨a,_,he'⟩ := Finset.mem_image.mp hi
    rw [he] at he'
    contradiction
  rcases side with _|(_|_) <;> simp [he,result,selected,Option.filter,pick,ht,ha,passes,hl,hu]

theorem testAt_value {R : RankData n H} {y : Flow.Tree Tuple}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i) :
    (testAt t h side missing p q).eval y =
      if result R h side missing p q (R.index h t) then 1 else 0 := by
  unfold testAt
  split
  · next hh =>
    cases side with
    | none =>
      dsimp only [Test.eval,test]
      rw [blockAt_value _ _ _ _ hx hr (TurnRead.carries k) (Nat.zero_le _) hh]
      simp [result,selected,Option.filter,pick,R.index_mem,passes]
    | some right =>
      dsimp only [Test.eval,test]
      rw [plus_value,tensor_value,
        blockAt_value _ _ _ _ hx hr (TurnRead.carries k) (Nat.zero_le _) hh,
        Adjacent.machine_value _ _ _ _ _ hx hr hh,
        Adjacent.machine_value _ _ _ _ _ hx hr hh,next_eq,next_eq]
      unfold result passes
      cases selected R h (some right) (R.index h t) <;> simp
      split_ifs <;> first | rfl | tauto
  next hh => rw [Test.eval_fixed,beyond t h side missing p q R hh]

end IntervalSums.Signed.Gram.PairRead
