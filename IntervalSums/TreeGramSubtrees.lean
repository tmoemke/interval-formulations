/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramBits
public import IntervalSums.Decorated

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit-size certificates from bounds on valid derivations

The certificate is needed only for the proof. Computing the dynamic
program does not require the table of maximum sizes or the finite
sets of trees. States with no valid derivations have zero entries and
are assigned capacity one.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
noncomputable section

namespace Capacity
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T) {N : ℕ}

private def largest (s : S) :=
  max 1 ((forest G (Fintype.card S) s).sup Tree.nodes)

private theorem largest_le {s : S} {x : Tree T} (h : G.Valid s x) :
    x.nodes ≤ largest G s :=
  (le_sup (f := Tree.nodes) ((mem_forest G _ _ _).mpr ⟨h,h.depth_lt_card⟩)).trans
    (le_max_right ..)

private theorem attained {s : S} (h : Productive G s) :
    ∃ x, G.Valid s x ∧ largest G s = x.nodes := by
  obtain ⟨x,hx⟩ := h
  have hn : (forest G (Fintype.card S) s).Nonempty :=
    ⟨x,(mem_forest G _ _ _).mpr ⟨hx,hx.depth_lt_card⟩⟩
  obtain ⟨y,hy,he⟩ := exists_mem_eq_sup _ hn Tree.nodes
  refine ⟨y,((mem_forest G _ _ _).mp hy).1,?_⟩
  have hp : 1 ≤ y.nodes := by cases y <;> simp [Tree.nodes]
  rw [largest,he,max_eq_right hp]

def ofNodes (hN : 0 < N) (hn : ∀ s x, G.Valid s x → x.nodes ≤ N) : Capacity G N where
  size := largest G
  pos s := le_max_left 1 ((forest G (Fintype.card S) s).sup Tree.nodes)
  le s := max_le hN (Finset.sup_le fun x hx => hn s x ((mem_forest G _ _ _).mp hx).1)
  fits t := by
    cases he : G.kids t with
    | leaf => exact True.intro
    | unary i =>
      intro hi
      obtain ⟨x,hx,hx'⟩ := attained G hi
      rw [hx']
      exact largest_le G (.unary t he hx)
    | split i j =>
      intro hi hj
      obtain ⟨x,hx,hx'⟩ := attained G hi
      obtain ⟨y,hy,hy'⟩ := attained G hj
      rw [hx',hy']
      exact largest_le G (.split t he hx hy)

end Capacity

section RankTree

variable {n H D : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules B}

theorem ordinary_nodes {s : Ordinary.State n H D S}
    {x : Tree (Ordinary.Tuple P X δ H D)}
    (h : (Ordinary.grammar P X δ H D).Valid s x) :
    x.nodes ≤ (n+1)*(H+2) := by
  refine (Ordinary.node_rectangle h).2.trans (Nat.mul_le_mul ?_ ?_)
  · unfold Ordinary.State.width
    omega
  omega

theorem decorated_nodes {s : Decorated.State n H D S B}
    {x : Tree (Decorated.Tuple P X δ H D W)}
    (h : (Decorated.grammar P X δ H D W).Valid s x) :
    x.nodes ≤ (n+1)*(H+2) := by
  rw [← Decorated.nodes_forget]
  exact ordinary_nodes (Decorated.forget_valid h)

open Classical

def decoratedCapacity [Fintype S] [Fintype A] [Fintype B]
    (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (H D : ℕ) (W : Decorated.Rules B) :
    Capacity (Decorated.grammar P X δ H D W) ((n+1)*(H+2)) :=
  Capacity.ofNodes _ (by positivity) (fun _ _ h => decorated_nodes h)

end RankTree
end
end IntervalSums.Flow.TreeGram
