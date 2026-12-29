/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalPriceCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Work to test a single verification slot

All claims used here are decoded by the one-pass rank calculation.
Each slot charges one local test and both relays, even for an exhausted
request. The key budget includes the comparisons for equality of two
unsorted finite sets. No enumeration of the natural numbers as a
function domain is involved.
-/
namespace IntervalSums.Enumerate.Local
open Finset Geometry Packets Protocol

variable {n H m : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)

def query (b : Tag n m) (e l k d : ℕ) (p : Fin 96) (i : Fin 3) : Demand :=
  { D.coords.request b e l k d p i with
    claimed := fun v => (readMark e b.2.2.val b.1 k d p i v).1 }

theorem query_eq (b : Tag n m) (e l k d : ℕ) (p : Fin 96) (i : Fin 3) :
    query D b e l k d p i = task P L w b e l k d p i := by
  rw [← D.coords.request_eq]
  simp only [query,readMark_val]
  rfl

theorem query_le (b : Tag n m) (e l k d : ℕ) (p : Fin 96) (i : Fin 3) :
    (query D b e l k d p i).keys.card ≤ width m := keys_le ..

/-- Compare finite names only. The record's grid and claimed functions
need never be compared extensionally. -/
def testChild (b : Tag n m) (e l j u k d bit : ℕ) (p : Fin 96) (i : Fin 3)
    (x : Option (Tag n m)) :
    Decidable (relay P L w e j u k d p i
      ((query D b (e+1) l k d p i).down e bit) x) := by
  cases x with
  | none => exact checkHolds ..
  | some t =>
    rw [relay,← query_eq D]
    apply checkMatch
    · change Route.threshold (e+1+d-k) _ _ = Route.threshold (e+(d+1)-k) _ _
      rw [show e+1+d=e+(d+1) by omega]
    · refine decidable_of_iff (D.coords.name b (e+1) l k d =
        D.coords.name t e j k (d+1)) ?_
      rw [query_eq,query_eq]
      exact D.coords.match_grid b t e l j k d

/-- Per key: three comparisons with the local split, or a terminal
test. At a relay: a scan for set equality and two claim evaluations.
The fixed overhead covers thresholds, masks, and finite grid names. -/
def keyOps (m z : ℕ) := 4 * (probeOps m z + 128) + 4 * width m

def requestOps (m z : ℕ) (g : Demand) :=
  256 * width m + 3 * coordOps z + g.keys.card * keyOps m z + 512

def requestBound (m z : ℕ) :=
  256 * width m + 3 * coordOps z + width m * keyOps m z + 512

theorem request_le (z : ℕ) (g : Demand) (h : g.keys.card ≤ width m) :
    requestOps m z g ≤ requestBound m z := by
  unfold requestOps requestBound
  gcongr

theorem down_le (g : Demand) (h : g.keys.card ≤ width m) (e bit : ℕ) :
    (g.down e bit).keys.card ≤ width m :=
  (card_filter_le _ _).trans h

def slotOps (m z : ℕ) := 3 * requestBound m z + 32

def leafSlot (b : Tag n m) (l u k d : ℕ) (p : Fin 96) (i : Fin 3) : Meter Bool :=
  let g := query D b 0 l k d p i
  (@decide _ (checkHolds g .leaf 0 l u),requestOps m (Fintype.card Z) g)

theorem leafSlot_iff (b : Tag n m) (l u k d : ℕ) (p : Fin 96) (i : Fin 3) :
    (leafSlot D b l u k d p i).1 = true ↔ (task P L w b 0 l k d p i).holds .leaf 0 l u := by
  simp only [leafSlot,decide_eq_true_eq,query_eq]

theorem leafSlot_le (b : Tag n m) (l u k d : ℕ) (p : Fin 96) (i : Fin 3) :
    (leafSlot D b l u k d p i).2 ≤ slotOps m (Fintype.card Z) := by
  apply (request_le _ _ (query_le D b 0 l k d p i)).trans
  unfold slotOps
  omega

def nodeSlot (b : Tag n m) (e l j u : ℕ) (x y : Option (Tag n m))
    (k d : ℕ) (p : Fin 96) (i : Fin 3) : Meter Bool :=
  let g := query D b (e+1) l k d p i
  let c := requestOps m (Fintype.card Z)
  (@decide _ (checkLocal g e l j u) &&
    (decide (g.fuel = 0) ||
      (@decide _ (testChild D b e l l j k d 0 p i x) &&
        @decide _ (testChild D b e l j u k d 1 p i y))),
    c g + c (g.down e 0) + c (g.down e 1) + 32)

theorem nodeSlot_iff (b : Tag n m) (e l j u : ℕ) (x y : Option (Tag n m))
    (k d : ℕ) (p : Fin 96) (i : Fin 3) :
    (nodeSlot D b e l j u x y k d p i).1 = true ↔
      let g := task P L w b (e+1) l k d p i
      g.localTest e l j u ∧ (0 < g.fuel →
        relay P L w e l j k d p i (g.down e 0) x ∧
        relay P L w e j u k d p i (g.down e 1) y) := by
  simp only [nodeSlot,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,query_eq]
  rw [imp_iff_not_or,Nat.not_lt,Nat.le_zero]

theorem nodeSlot_le (b : Tag n m) (e l j u : ℕ) (x y : Option (Tag n m))
    (k d : ℕ) (p : Fin 96) (i : Fin 3) :
    (nodeSlot D b e l j u x y k d p i).2 ≤ slotOps m (Fintype.card Z) := by
  have h := query_le D b (e+1) l k d p i
  have h₁ := request_le (Fintype.card Z) _ h
  have h₂ := request_le (Fintype.card Z) _ (down_le _ h e 0)
  have h₃ := request_le (Fintype.card Z) _ (down_le _ h e 1)
  simp only [nodeSlot,slotOps]
  omega

end IntervalSums.Enumerate.Local
