/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSeekOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Selecting the occupied neighbor

When a neighboring rank bucket is occupied, the nearest occupied
physical interval on that side is its fiber. No bound on the meeting
distance is required.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated Comparison.Pivot.Band.MarkRoute

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ) (right : Bool)

local notation "T" => Decor P X δ H E (TurnRead.rules k)
local notation "G" => grammar P X δ H E (TurnRead.rules k)

def onSide (v : T) : Bool :=
  ((src v).1.level.val == h) && (src v).2.isSome &&
    (if right then decide (t.val < (src v).1.lo.val) else decide ((src v).1.hi.val < t.val))

theorem onSide_iff (v : T) :
    onSide t h right v ↔ source h (src v) ∧
      (if right then t.val < (src v).1.lo.val else (src v).1.hi.val < t.val) := by
  cases right <;> simp [onSide,source]

private theorem some_total {V : Type} (f : V → ℚ) (x : Tree V) (hn : subtotal f x ≠ 0) :
    ∃ y ∈ x.subtrees, f y.top ≠ 0 := by
  by_contra! h
  apply hn
  clear hn
  induction x with
  | leaf => exact h _ List.mem_cons_self
  | unary a x ih =>
    rw [subtotal,ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy)),add_zero]
    exact h _ List.mem_cons_self
  | split a x y ih jh =>
    rw [subtotal,ih (fun _ hy => h _ (List.mem_cons_of_mem _ (List.mem_append_left _ hy))),
      jh (fun _ hy => h _ (List.mem_cons_of_mem _ (List.mem_append_right _ hy))),add_zero,add_zero]
    exact h _ List.mem_cons_self

variable {x y : Tree (Decor P X δ H E (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)

include hx in
theorem some_over (hh : h ≤ H+1) : ∃ y ∈ x.subtrees, Over t h y.top := by
  have he := readAt_value id t h (fun _ : Fin (2^0) => 1)
    (TurnRead.carries k) (Nat.zero_le k) hh hx
  rw [readAt,additive_value] at he
  obtain ⟨y,hy,hn⟩ := some_total _ _ (he.trans_ne one_ne_zero)
  refine ⟨y,hy,?_⟩
  unfold priceAt at hn
  cases hb : y.top.val.2.1 with
  | none => simp [hb] at hn
  | some b =>
    simp only [hb] at hn
    split at hn
    · next hu => exact ⟨⟨hu.1,by change y.top.val.2.1.isSome; simp [hb]⟩,hu.2⟩
    contradiction

include hx hr in
theorem over_iff (hy : y ∈ x.subtrees) (hs : source h (src y.top)) :
    Over t h y.top ↔ R.index h t = R.index h (src y.top).1.lo := by
  have hc := TurnRead.canonical_mem_subtrees hx (fun i => (hr i).symm) hy
    (Option.isSome_iff_ne_none.mp hs.2)
  rw [Over,and_iff_right hs,← hs.1]
  exact (hc.fibre t).symm

include hx hr in
theorem side_iff (hy : y ∈ x.subtrees) (hs : source h (src y.top)) :
    onSide t h right y.top ↔
      (if right then R.index h t < R.index h (src y.top).1.lo
       else R.index h (src y.top).1.lo < R.index h t) := by
  have hc := over_iff t h hx hr hy hs
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hy
  have hu : (src y.top).1.lo.val ≤ (src y.top).1.hi.val := by
    subst y
    exact (Ordinary.node_rectangle (forget_valid (Tree.valid_subtree hx.2 i))).1
  have hd := over_iff (src y.top).1.hi h hx hr hy hs
  have hh := hd.mp ⟨hs,hu,lt_add_one _⟩
  rw [onSide_iff,and_iff_right hs]
  cases right
  · simp only [Bool.false_eq_true,if_false]
    constructor
    · intro he
      refine lt_of_le_of_ne (hh.symm.le.trans (R.index_mono h (Fin.le_def.mpr he.le))) ?_
      intro h'
      exact he.not_ge (Nat.le_of_lt_succ (hc.mpr h'.symm).2.2)
    exact fun he => lt_of_not_ge (fun he' =>
      he.not_ge ((R.index_mono h (Fin.le_def.mpr he')).trans_eq hh))
  simp only [if_true]
  constructor
  · intro he
    exact lt_of_le_of_ne (R.index_mono h (Fin.le_def.mpr he.le)) (fun h => he.not_ge (hc.mpr h).2.1)
  exact fun he => lt_of_not_ge (fun he' => he.not_ge (R.index_mono h (Fin.le_def.mpr he')))

include hx hr in
theorem neighbor_found (hh : h ≤ H+1) (u : Fin (n+1))
    (hu : if right then R.index h t + 1 = R.index h u else R.index h u + 1 = R.index h t) :
    ∃ y ∈ x.subtrees, found right (onSide t h right) x = some y ∧ Over u h y.top := by
  obtain ⟨z,hz,hz'⟩ := some_over u h hx hh
  have hc := (over_iff u h hx hr hz hz'.1).mp hz'
  have hq : onSide t h right z.top := by
    rw [side_iff t h right hx hr hz hz'.1,← hc]
    cases right <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega
  have hit : (found right (onSide t h right) x).isSome := List.find?_isSome.mpr
    ⟨z,mem_visits.mpr hz,hq⟩
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hit
  have hy' := mem_visits.mp (List.mem_of_find?_eq_some hy)
  have he := find_extreme (r := earlier right) (fun _ => by unfold earlier; split <;> exact le_rfl)
    (visits_sorted right hx.2) hy (mem_visits.mpr hz) hq
  have hp : onSide t h right y.top := List.find?_some (a := y) hy
  have hs := ((onSide_iff ..).mp hp).1
  have ha := ((side_iff t h right hx hr hy' hs).mp hp)
  refine ⟨y,hy',hy,(over_iff u h hx hr hy' hs).mpr ?_⟩
  unfold earlier at he
  cases right <;> simp only [Bool.false_eq_true,if_false,if_true] at he hu ha
  · have hh' := (over_iff (src y.top).1.hi h hx hr hy' hs)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hy'
    have hle : (src y.top).1.lo.val ≤ (src y.top).1.hi.val := by
      subst y
      exact (Ordinary.node_rectangle (forget_valid (Tree.valid_subtree hx.2 i))).1
    have hu' := hh'.mp ⟨hs,hle,lt_add_one _⟩
    have := (R.index_mono h (Fin.le_def.mpr ((Nat.le_of_lt_succ hz'.2.2).trans he))).trans_eq hu'
    exact le_antisymm this (Nat.le_of_succ_le_succ (show _ ≤ _ from le_trans ha hu.ge))
  · have := R.index_mono h (Fin.le_def.mpr (he.trans hz'.2.1))
    exact le_antisymm (hu.ge.trans ha) this

end IntervalSums.Flow.TreeGram.Automaton
