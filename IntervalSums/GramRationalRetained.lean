/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPanel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the retained ancestors of a pivot record
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational
open Finset Search Comparison.Pivot.Band

def ancestor : Requests → ℕ → ℕ → ℕ → Bool
  | .empty, _, _, _ => false
  | .pivot _ a b, o, i, j =>
    decide (o < i) && (decide (j = o) ||
      if i < o+1+a.size then ancestor a (o+1) i j else ancestor b (o+1+a.size) i j)

theorem ancestor_iff (x : Requests) (o i j : ℕ) :
    ancestor x o i j ↔ x.ancestor o i j := by
  induction x generalizing o with
  | empty => simp [ancestor,Requests.ancestor]
  | pivot _ a b ha hb =>
    rw [ancestor,Requests.ancestor]
    split <;> simp [ha,hb]

def retained (x : Requests) (K : Finset (Fin x.size)) : Finset (Fin x.size) :=
  univ.filter (fun i => ∃ j ∈ K, i = j ∨ ancestor x 0 j i)

theorem retained_eq (x : Requests) (K : Finset (Fin x.size)) : retained x K = x.kept K := by
  ext
  simp [retained,Requests.mem_kept,ancestor_iff,Requests.prior]

def keptFintype (x : Requests) (K : Finset (Fin x.size)) : Fintype (x.kept K) :=
  retained_eq x K ▸ (inferInstance : Fintype (retained x K))

end IntervalSums.Anchor.Subdivision.Slice.Rational
