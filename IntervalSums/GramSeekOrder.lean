/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSeek
public import IntervalSums.PairAddressSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Extremal occupied intervals in a tree

Preorder with the left child first has increasing lower cuts. With
the right child first it has decreasing upper cuts. The first matching
node is therefore extremal in the chosen direction.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated
noncomputable section

theorem find_extreme {A : Type} {r : A → A → Prop} (refl : ∀ a, r a a)
    {l : List A} (hl : l.Pairwise r) {p : A → Bool} {a b : A}
    (ha : l.find? p = some a) (hb : b ∈ l) (hp : p b) : r a b := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    rw [List.find?_cons] at ha
    split at ha
    · cases Option.some.inj ha
      rcases List.mem_cons.mp hb with rfl|hb
      · exact refl _
      exact (List.pairwise_cons.mp hl).1 b hb
    next h =>
      exact ih (List.pairwise_cons.mp hl).2 ha
        ((List.mem_cons.mp hb).resolve_left (by rintro rfl; simp [h] at hp))

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (right : Bool)

local notation "T" => Decor P X δ H E (TurnRead.rules k)
local notation "G" => grammar P X δ H E (TurnRead.rules k)

def earlier (x y : Tree T) :=
  if right then (src x.top).1.lo.val ≤ (src y.top).1.lo.val
  else (src y.top).1.hi.val ≤ (src x.top).1.hi.val

variable {s : Decorated.State n H E S (Fin (2^k))}
    {x : Tree (Decor P X δ H E (TurnRead.rules k))}

private theorem rect_here (hx : (G).Valid s x) {y : Tree T} (hy : y ∈ visits right x) :
    (src y.top).1.lo.val ≤ (src y.top).1.hi.val := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (mem_visits.mp hy)
  subst y
  exact (Ordinary.node_rectangle (forget_valid (Tree.valid_subtree hx i))).1

private theorem earlier_top (hx : (G).Valid s x) {y : Tree T}
    (hy : y ∈ visits right x) : earlier right x y := by
  have he := subtree_span hx (mem_visits.mp hy)
  have ht : src x.top = s := by cases hx <;> rfl
  unfold earlier
  rw [ht]
  split
  · exact he.1
  exact he.2

theorem visits_sorted (hx : (G).Valid s x) :
    (visits right x).Pairwise (earlier right) := by
  classical
  induction hx with
  | leaf => simp [visits]
  | unary v he hy ih =>
    rw [visits,List.pairwise_cons]
    exact ⟨fun _ h => earlier_top _ (.unary v he hy) (List.mem_cons_of_mem _ h),ih⟩
  | @split v u w he y z hy hz ih jh =>
    have hv : (G).Valid (src v) (.split v y z) := .split v he hy hz
    have hu := Upper.NamedKey.GridFit.PairAddress.split_of_valid hv
      (Tree.count_top_pos _) he
    rw [visits,List.pairwise_cons]
    refine ⟨fun _ h => earlier_top _ hv (List.mem_cons_of_mem _ h),?_⟩
    cases right
    · simp only [Bool.false_eq_true,if_false,List.pairwise_append]
      refine ⟨jh,ih,?_⟩
      intro b hb a ha
      have h₁ := (subtree_span hy (mem_visits.mp ha)).2
      have h₂ := (subtree_span hz (mem_visits.mp hb)).1
      have h₃ := rect_here false hz hb
      exact h₁.trans ((Nat.le_succ _).trans_eq hu.mid
        |>.trans (h₂.trans h₃))
    · rw [if_pos rfl,List.pairwise_append]
      refine ⟨ih,jh,?_⟩
      intro a ha b hb
      have h₁ := (subtree_span hy (mem_visits.mp ha)).2
      have h₂ := (subtree_span hz (mem_visits.mp hb)).1
      have h₃ := rect_here true hy ha
      exact h₃.trans (h₁.trans (((Nat.le_succ _).trans_eq hu.mid).trans h₂))

end
end IntervalSums.Flow.TreeGram.Automaton
