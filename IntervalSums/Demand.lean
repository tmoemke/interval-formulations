/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Route

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One split of the packet verifier

Only a restriction of the claims is compared on the edge to a child.
Once the search depth is exhausted, no child is consulted.
-/
namespace IntervalSums.Packets
open Marks Finset

structure Demand where
  z : ℕ → ℕ
  grid : ℕ → ℕ
  claimed : ℕ → ℕ
  fuel : ℕ
  start : ℕ
  keys : Finset ℕ

namespace Demand

def holds (g : Demand) (T : Tree) (e l u : ℕ) :=
  Route.packet g.z (fun _ => g.grid) g.claimed T g.fuel e l u g.start g.keys

def down (g : Demand) (e bit : ℕ) : Demand :=
  let a := g.start + bit*2^e
  { g with fuel := g.fuel-1, start := a, keys := Route.inside g.z g.keys a (2^e) }

structure Matches (g t : Demand) : Prop where
  z : g.z = t.z
  grid : g.grid = t.grid
  fuel : g.fuel = t.fuel
  start : g.start = t.start
  keys : g.keys = t.keys
  claims : ∀ i ∈ g.keys, g.claimed i = t.claimed i

theorem Matches.iff {g t : Demand} (h : Matches g t) (T : Tree) (e l u : ℕ) :
    g.holds T e l u ↔ t.holds T e l u := by
  unfold holds
  rw [Route.restrict _ _ _ _ _ _ _ _ _ _ h.claims,h.z,h.grid,h.fuel,h.start,h.keys]

def localTest (g : Demand) (e l s u : ℕ) : Prop :=
  if g.fuel = 0 then g.holds (.node s .gap .gap) (e+1) l u
  else Route.stop g.z (fun _ => g.grid) g.claimed g.keys g.start (2^e) l s u

theorem split_iff (g : Demand) (L R : Tree) (e l s u : ℕ) :
    g.holds (.node s L R) (e+1) l u ↔ g.localTest e l s u ∧
      (0 < g.fuel → (g.down e 0).holds L e l s ∧ (g.down e 1).holds R e s u) := by
  unfold localTest
  by_cases hf : g.fuel = 0
  · simp only [hf,if_true,lt_self_iff_false,false_implies,and_true,holds,Route.packet_iff,
      Tree.locate]
  · have hp := Nat.pos_of_ne_zero hf
    rw [if_neg hf]
    simp only [hp,true_implies,holds,down,zero_mul,add_zero,one_mul]
    conv_lhs =>
      rw [← Nat.succ_pred_eq_of_pos hp,Route.packet]
    rfl

end Demand
end IntervalSums.Packets
