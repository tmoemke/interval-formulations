/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.WindowBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Which ancestors can force a bin inside a group?

Consider a group of marks whose bins form the interval [o, o+k]. The
global search range may extend past the group. When it cuts off some
of the group's bins, the endpoint cutting them off must be the result
of an earlier pivot belonging to the group itself.
-/

namespace IntervalSums.Anchor.Search.Requests

variable {R n : ℕ} (x : Requests) (m : ℕ) (f : Answers x.size R)

theorem group_bounds (S : Finset (Fin x.size)) (lo hi : Fin x.size → ℕ)
    (hc : ∀ i ∈ S, ∀ j, x.prior i j → j ∈ S)
    (hr : ∀ i ∈ S, lo i ≤ hi i ∧ hi i ≤ m)
    (hm : ∀ i ∈ S, ∀ j ∈ S, x.leftOf i j → lo i ≤ lo j ∧ hi i ≤ hi j)
    (hw : ∀ i ∈ S, x.lengths 0 m f i ≤ R)
    (ht : ∀ i ∈ S, ∀ r : Fin R, r.val < x.lengths 0 m f i →
      let j := x.midpoint 0 m f (i,r)
      (j < lo i → f (i,r) j = false) ∧ (hi i ≤ j → f (i,r) j = true))
    (e : Fin n ↪ Fin x.size) (o k : ℕ) (hS : ∀ i, e i ∈ S)
    (hg : ∀ i, lo (e i) = o ∧ hi (e i) = o+k)
    (hL : ∀ i j, j ∈ S → x.leftOf j (e i) → (∃ r, e r = j) ∨ hi j ≤ o)
    (hR : ∀ i j, j ∈ S → x.leftOf (e i) j → (∃ r, e r = j) ∨ o+k ≤ lo j)
    (i : Fin n) :
    let w := x.spanAt 0 m f (e i)
    (o ≤ x.guess m f (e i) ∧ x.guess m f (e i) ≤ o+k) ∧
    (w.1 ≤ o ∨ ∃ j, x.prior (e i) (e j) ∧ x.leftOf (e j) (e i) ∧
      w.1 = x.guess m f (e j)) ∧
    (o+k ≤ w.2 ∨ ∃ j, x.prior (e i) (e j) ∧ x.leftOf (e i) (e j) ∧
      w.2 = x.guess m f (e j)) := by
  have hb := x.window_bounds_on m f S lo hi hc hr hm hw ht
  obtain ⟨_,_,hl,hu⟩ := x.span_bounds m f (e i)
  refine ⟨?_,?_,?_⟩
  · simpa only [(hg i).1,(hg i).2] using (hb _ (hS i)).1
  · rcases hl with hl|⟨j,hj,hij,he⟩
    · exact Or.inl (hl.trans_le (Nat.zero_le _))
    have hjS := hc _ (hS i) _ hj
    rcases hL i j hjS hij with ⟨r,rfl⟩|hs
    · exact Or.inr ⟨r,hj,hij,he⟩
    exact Or.inl (he.trans_le ((hb _ hjS).1.2.trans hs))
  · rcases hu with hu|⟨j,hj,hij,he⟩
    · exact Or.inl (((hg i).2.symm.trans_le (hr _ (hS i)).2).trans_eq hu.symm)
    have hjS := hc _ (hS i) _ hj
    rcases hR i j hjS hij with ⟨r,rfl⟩|hs
    · exact Or.inr ⟨r,hj,hij,he⟩
    exact Or.inl ((hs.trans (hb _ hjS).1.1).trans_eq he.symm)

end IntervalSums.Anchor.Search.Requests
