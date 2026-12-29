/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing one packet with finite arithmetic

At a child the thresholds are identical by arithmetic on the heights.
The grid equality reduces to equality of two finite names. Only claims
at the remaining keys are compared.
-/
namespace IntervalSums.Enumerate
open Packets Geometry Protocol

variable {n H m : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}

def checkHolds (g : Demand) (T : Marks.Tree) (e l u : ℕ) :
    Decidable (g.holds T e l u) :=
  decidable_of_iff _ (Route.packet_iff ..).symm

def checkLocal (g : Demand) (e l s u : ℕ) : Decidable (g.localTest e l s u) := by
  unfold Demand.localTest
  split
  · exact checkHolds ..
  · unfold Route.stop
    infer_instance

def checkMatch (g t : Demand) (hz : g.z = t.z) (hg : Decidable (g.grid = t.grid)) :
    Decidable (g.Matches t) := by
  letI := hg
  exact decidable_of_iff (g.grid = t.grid ∧ g.fuel = t.fuel ∧
      g.start = t.start ∧ g.keys = t.keys ∧ ∀ i ∈ g.keys, g.claimed i = t.claimed i)
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨hz,a,b,c,d,e⟩,
      fun h => ⟨h.grid,h.fuel,h.start,h.keys,h.claims⟩⟩

namespace Coordinates
variable (C : Coordinates P L w)

def request (b : Tag n m) (e l k d : ℕ) (p : Fin 96) (i : Fin 3) : Demand where
  z := Route.threshold (e+d-k) (m-k/2) (pick k 0 p i)
  grid := lookup (C.eval (e+d-k)) (precision m k) (C.name b e l k d)
  claimed := read e b.2.2.val b.1 k d p i
  fuel := k+(m-k/2)-d
  start := offset e d b.2.2.val
  keys := pendingAt m k e d b.2.2.val (pick k 0 p i)

theorem request_eq (b : Tag n m) (e l k d : ℕ) (p : Fin 96) (i : Fin 3) :
    C.request b e l k d p i = task P L w b e l k d p i := by
  unfold request
  rw [C.eval_eq]
  rfl

theorem match_grid (b t : Tag n m) (e l j k d : ℕ) :
    C.name b (e+1) l k d = C.name t e j k (d+1) ↔
      grid P L w b (e+1) l k d = grid P L w t e j k (d+1) := by
  rw [C.grid_eq b,C.grid_eq t,show e+1+d = e+(d+1) by omega]
  exact (reader_injective (coord_ge n _ _) (precision_pos m k)).eq_iff.symm

def checkRelay (b : Tag n m) (e l j u k d bit : ℕ) (p : Fin 96) (i : Fin 3)
    (x : Option (Tag n m)) :
    Decidable (relay P L w e j u k d p i ((task P L w b (e+1) l k d p i).down e bit) x) := by
  cases x with
  | none =>
    rw [← C.request_eq]
    exact checkHolds _ _ _ _ _
  | some t =>
    rw [← C.request_eq,relay,← C.request_eq]
    apply checkMatch
    · change Route.threshold (e+1+d-k) _ _ = Route.threshold (e+(d+1)-k) _ _
      rw [show e+1+d=e+(d+1) by omega]
    · refine decidable_of_iff (C.name b (e+1) l k d = C.name t e j k (d+1)) ?_
      rw [C.request_eq,C.request_eq]
      exact C.match_grid b t e l j k d

end Coordinates
end IntervalSums.Enumerate

