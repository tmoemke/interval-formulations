/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CrossBudget
public import IntervalSums.StableSlots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restricting an adaptive transcript to a smaller allocation

A search in the larger table restricts to a legal local record in the
smaller table. No numerical comparison of the two walk budgets is
needed. The entire local record, including the absent slots, agrees
with the selected part of the larger one.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s a' b' s' R R' : ℕ} {hU : 0 < U} {x : Requests}
    {K J : Finset (Fin x.size)} {i : Fin x.size} {p q : Fin x.size → Rule d}
    (t : Seed U hU) (F : Scale x m a b s) (G : Scale x m a' b' s')
    (hk : K.card ≤ s) (hj : J.card ≤ s')
    {y : Replies x.size (walks s b) U} {z : Replies x.size (walks s' b') U}

namespace CrossBudget

def stableRecord (p : Fin x.size → Rule d) (y : Replies x.size (walks s b) U) :=
  Stable.extend (Padding.strip (record (readout t F p K hk) univ y))

theorem stable_visible (p : Fin x.size → Rule d) (y : Replies x.size (walks s b) U) :
    stableRecord t F hk p y ∈ Stable.visible x s b U K :=
  Stable.extend_visible_iff.mpr (Padding.mem_family.mp
    (covered_visible (p := p) t F hk univ y))

theorem restrict_entry (sub : K ⊆ J) (h : Compatible x K J p q y z) :
    Stable.restrict K (stableRecord t G hj q z) = stableRecord t F hk p y := by
  funext l
  rcases l with ⟨⟨j,r⟩,u⟩
  by_cases he : j ∈ x.kept K
  · rw [Stable.restrict,Stable.mask,if_pos he]
    exact (congrFun (congrFun (entry_eq t F G hk hj h he (x.kept_mono sub he)) r) u).symm
  have hc := (Stable.mem_visible.mp (stable_visible t F hk p y)).2.2
  rw [Stable.restrict,Stable.mask,if_neg he]
  exact (hc j he r u).symm

/-- Keep numerical walk indices and pad missing replies with zero. -/
def resize {P : ℕ} (R : ℕ) (z : Replies P R' U) : Replies P R U := fun l =>
  if h : l.1.2.val < R' then z ((l.1.1,⟨l.1.2.val,h⟩),l.2) else 0

theorem resize_eq {P : ℕ} (z : Replies P R' U) (j : Fin P)
    (r : Fin R) (v : Fin R') (e : r.val = v.val) (u : Slot (steps U)) :
    resize R z ((j,r),u) = z ((j,v),u) := by
  have he := e.trans_lt v.isLt
  simp only [resize,dif_pos he,show (⟨r.val,he⟩ : Fin R') = v from Fin.ext e]

theorem resize_compatible (hp : ∀ j ∈ x.kept K, p j = q j) :
    Compatible x K J p q (resize R z) z :=
  ⟨fun j h _ => hp j h, fun j _ _ => resize_eq z j⟩

include F hk in
theorem resize_visible (sub : K ⊆ J) (hp : ∀ j ∈ x.kept K, p j = q j)
    (z : Replies x.size (walks s' b') U) :
    Stable.restrict K (stableRecord t G hj q z) ∈ Stable.visible x s b U K ∧
    ∀ j ∈ x.kept K, proxy x p t m (resize (walks s b) z) j = proxy x q t m z j := by
  have hc : Compatible x K J p q (resize (walks s b) z) z := resize_compatible hp
  rw [restrict_entry t F G hk hj sub hc]
  exact ⟨stable_visible ..,fun _ hi => same t F G hk hj hc hi (x.kept_mono sub hi)⟩

end CrossBudget
end
end IntervalSums.Comparison.Pivot.Band
