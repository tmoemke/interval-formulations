/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReadersCross
public import IntervalSums.GramBlocks
public import IntervalSums.GramTestOps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An executable upward-arm test

Each side reads a residue and the physical endpoints in two states.
A third reader checks the common ancestor. The missing case is split
into disjoint failures at the left, right and ancestor tests. This uses
only positive sums, even when the missing case must be accepted.
-/
namespace IntervalSums.Signed.Gram.Rising
open Flow.TreeGram Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions RankData

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (C : Cuts) (u : ℕ) (b : Fin 16)
    (d : Fin (Full.cap m)) (t : Fin (1+d.val))
    (missing : Bool) (p : ShortHeader.Tag m → ℕ → ℕ → Bool) (q : ℕ → ℕ → Bool)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def query (L R : Fin (n+1)) (h a : ℕ) (missing : Bool) (f g : ℕ → ℕ → Bool) : Test Tuple :=
  let l (r : Bool) (v : ℕ → ℕ → Bool) : Automaton Tuple Bool :=
    blockAt id L h (fun i j (x : Fin (2^a)) =>
      if (decide (x.val + 1 = 2^(a-1)) = r) ∧ v i (j+1) then 1 else 0)
  let r (s : Bool) (v : ℕ → ℕ → Bool) : Automaton Tuple Bool :=
    blockAt id R h (fun i j (x : Fin (2^a)) =>
      if (decide (x.val = 2^(a-1)) = s) ∧ v i (j+1) then 1 else 0)
  let c (s : Bool) : Automaton Tuple Bool :=
    blockAt id R (h+a) (fun i j (_ : Fin (2^0)) =>
      if decide (i ≤ L.val ∧ L.val ≤ j) = s then 1 else 0)
  let any := fun _ _ : ℕ => true
  let fail := (l false any).plus ((l true any).tensor
    ((r false any).plus ((r true any).tensor (c false))))
  let pass := (l true f).tensor ((r true g).tensor (c true))
  test (pass.plus (fail.scale (if missing then 1 else 0)))

def read : Test Tuple :=
  if valid C b d t n H u then
    query (left n (edge C b d t)) (right n (edge C b d t)) (u-t.val) d.val missing
      (if (side b).2 then q else p (tag b d t)) (if (side b).2 then p (tag b d t) else q)
  else Test.fixed (if missing then 1 else 0)

local notation "run" => read (P := P) (X := X) (δ := δ) (H := H) (D := D) (k := k)

theorem read_states : (run C u b d t missing p q).states ≤ 2^5 := by
  unfold read
  split
  · simp [query,Test.states,test]
  rw [Test.states_fixed]
  decide

private theorem combine (l r c m f g : Bool) :
    (if l ∧ f then (1:ℚ) else 0) * ((if r ∧ g then 1 else 0) * (if c then 1 else 0)) +
      (if m then 1 else 0) * ((if l = false then 1 else 0) + (if l then 1 else 0) *
        ((if r = false then 1 else 0) + (if r then 1 else 0) * (if c = false then 1 else 0))) =
      if (if l ∧ r ∧ c then f && g else m) then 1 else 0 := by
  cases l <;> cases r <;> cases c <;> simp
  cases f <;> cases g <;> simp

private theorem query_value (L R : Fin (n+1)) (h a : ℕ) (missing : Bool) (f g : ℕ → ℕ → Bool)
    {Y : RankData n H} {y : Flow.Tree Tuple}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = Y.r i) (hh : h + a ≤ H + 1) (ha : a ≤ k) :
    (query L R h a missing f g).eval y =
      let i := Y.index h L
      let j := Y.index h R
      let B := Y.block h i
      let E := Y.block h j
      if (if Cross a i j then f B.lo (B.hi+1) && g E.lo (E.hi+1) else missing) then 1 else 0 := by
  have hh' : h ≤ H+1 := by omega
  simp only [query,Test.eval,test,plus_value,scale_value,tensor_value,
    blockAt_value _ _ h _ hx hr (TurnRead.carries k) ha hh',
    blockAt_value _ _ (h+a) _ hx hr (TurnRead.carries k) (Nat.zero_le _) hh,
    (Y.mem_block (Y.index_mem (h+a) R) L),Turns.memory,and_true,Cross]
  simp only [Y.index_add]
  simpa only [decide_eq_true_eq] using combine
    (decide (Y.index h L % 2^a + 1 = 2^(a-1))) (decide (Y.index h R % 2^a = 2^(a-1)))
    (decide (Y.index h L / 2^a = Y.index h R / 2^a)) missing
    (f (Y.block h (Y.index h L)).lo ((Y.block h (Y.index h L)).hi+1))
    (g (Y.block h (Y.index h R)).lo ((Y.block h (Y.index h R)).hi+1))

theorem read_value (r : Cuts.Realized n H m u C) {y : Flow.Tree Tuple}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = r.X.r i)
    (hu : u ≤ H+1) (hk : Full.cap m ≤ k) :
    (read C u b d t missing p q).eval y =
      if ((Cuts.allBlocks r.cuts r.occ b ⟨d,.inl t⟩).map fun a =>
        p a.tag a.source.lo (a.source.hi+1) && q a.target.lo (a.target.hi+1)).getD missing
      then 1 else 0 := by
  erw [outcome_eq b d t r.cuts r.occ missing p q hu]
  unfold read outcome
  split
  · next hv =>
    rw [query_value _ _ _ _ _ _ _ hx hr hv.2.2.2.1 (d.isLt.le.trans hk)]
    simp only [active,and_iff_right hv,accept]
    cases hs : (side b).2
    · rfl
    simp [Bool.and_comm]
  next hv => rw [if_neg (show ¬active C b d t r.X u from fun h => hv h.1),Test.eval_fixed]

end IntervalSums.Signed.Gram.Rising
