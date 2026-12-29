/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OccurrenceOnce
public import IntervalSums.GridEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical turn memory of an occupied tuple

A label at a tuple of positive count must be the turn suffix read at
its first cut. The test for that label contributes one there, and every
other contribution is nonnegative. Correct physical cuts therefore
determine the label from the occupied block index.
-/
namespace IntervalSums.TurnRead
open Classical Decorated Flow
noncomputable section

private theorem count_le_read {R T : Type} [DecidableEq T] {G : System R T}
    {s : R} {y : Flow.Tree T} (hy : G.Valid s y) (v : T) (f : T → ℝ)
    (hf : ∀ w, 0 ≤ f w) (one : ∀ z, G.Valid (G.src v) z → f v = 1) :
    y.count v ≤ y.total f := by
  have step (w : T) {z} (hz : G.Valid (G.src w) z) :
      (if w = v then (1 : ℝ) else 0) ≤ f w := by
    split
    · subst w
      exact (one z hz).ge
    · exact hf w
  unfold Flow.Tree.count
  induction hy with
  | leaf w e => exact step w (.leaf w e)
  | unary w e h ih => exact add_le_add (step w (.unary w e h)) ih
  | split w e h h' ih ih' =>
    exact add_le_add (step w (.split w e h h')) (add_le_add ih ih')

variable {n H D k m j : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    [DecidableEq (Tuple P X δ H D (rules k))]
    {y : Flow.Tree (Tuple P X δ H D (rules k))}
    {v : Tuple P X δ H D (rules k)} {b : Fin (2^k)}
    (hy : (grammar P X δ H D (rules k)).Accepted y)
    (hv : 0 < y.count v) (hb : (src v).2 = some b)

include hy hv hb

theorem occupied_memory :
    b = Turns.memory k (rank y (src v).1.lo / 2^(src v).1.level.val) := by
  let g : Fin (2^k) → ℝ := fun z => if z = b then 1 else 0
  let f : Tuple P X δ H D (rules k) → ℝ :=
    observe (localRead id (src v).1.level.val (src v).1.lo.val g)
  have hf (w) : 0 ≤ f w := by
    unfold f observe
    cases (src w).2
    · exact le_rfl
    · simp only [localRead,g]
      split_ifs <;> norm_num
  have hp : 0 < y.total f := by
    refine hv.trans_le (count_le_read hy.2 v f hf ?_)
    intro z hz
    have ho : (src v).1.lo.val ≤ (src v).1.hi.val :=
      (Ordinary.node_rectangle (forget_valid hz)).1
    have hm : Turns.memory k b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    unfold f observe
    rw [hb]
    simp [localRead,g,hm,Nat.lt_succ_of_le ho]
  have hh : (src v).1.level.val ≤ H+1 := Nat.le_of_lt_succ (src v).1.level.isLt
  have hr := read id (src v).1.lo g (carries k) le_rfl hh hy
  change y.total f = _ at hr
  rw [hr] at hp
  by_contra hn
  unfold g at hp
  rw [if_neg (Ne.symm hn)] at hp
  exact lt_irrefl _ hp

variable {R : RankData n H} (hr : ∀ t, R.r t = rank y t)
    (hj : j ∈ R.occupied (src v).1.level.val)

include hr hj

theorem occupied_memory_index
    (hl : (src v).1.lo.val = (R.block (src v).1.level.val j).lo) :
    b = Turns.memory k j := by
  have hi := (R.mem_block hj (src v).1.lo).mp
    ⟨hl.ge,hl.le.trans (R.block _ _).nonempty⟩
  rw [occupied_memory hy hv hb,← hr]
  exact congrArg (Turns.memory k) hi

theorem occupied_memory_cuts {C : RankData.Cuts}
    (hc : C.Correct R m (src v).1.level.val j) (hl : (src v).1.lo.val = C.lo) :
    b = Turns.memory k j :=
  occupied_memory_index hy hv hb hr hj (hl.trans hc.left)

end
end IntervalSums.TurnRead
