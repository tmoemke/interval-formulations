/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Enumerate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Visit bounds for finite products and filters

All factors may be empty. We bound both the size of the intermediate
lists and the number of visits used to generate them.
-/
namespace IntervalSums.Enumeration
variable {α β : Type}

structure Fits (a : Enumeration α) (R k : ℕ) : Prop where
  base : 3 ≤ R
  count : a.entries.length ≤ R^k
  cost : a.visits ≤ R^k

namespace Fits

variable {a : Enumeration α} {b : Enumeration β} {R k l : ℕ}

theorem mono (ha : a.Fits R k) (hle : k ≤ l) : a.Fits R l := by
  have he := Nat.pow_le_pow_right (by have := ha.base; omega : 0 < R) hle
  exact ⟨ha.base,ha.count.trans he,ha.cost.trans he⟩

theorem fins {n : ℕ} (hR : 3 ≤ R) (hn : n ≤ R^k) : (fins n).Fits R k :=
  ⟨hR,by simpa only [Enumeration.fins,List.length_finRange] using hn,hn⟩

private theorem next (hR : 3 ≤ R) (k : ℕ) :
    R^k + R^k + R^k ≤ R^(k+1) := by
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ hR)
  omega

theorem prod (ha : a.Fits R k) (hb : b.Fits R l) : (a.prod b).Fits R (k+l+1) := by
  have hp := ha.base
  have hx := (ha.mono (by omega : k ≤ k+l)).cost
  have hy := (hb.mono (by omega : l ≤ k+l)).cost
  have hc : a.entries.length*b.entries.length ≤ R^(k+l) := by
    rw [pow_add]
    exact Nat.mul_le_mul ha.count hb.count
  refine ⟨hp,?_,(Nat.add_le_add (Nat.add_le_add hx hy) hc).trans (next hp _)⟩
  simp only [Enumeration.prod,List.length_product]
  exact hc.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem option (ha : a.Fits R k) : a.option.Fits R (k+1) := by
  have hn := next ha.base k
  have hp := ha.base
  have hx := ha.count
  have ht := ha.cost
  have : 1 ≤ R^k := Nat.one_le_pow _ _ (by omega)
  constructor
  · exact hp
  · simp only [Enumeration.option,List.length_cons,List.length_map]
    omega
  · simp only [Enumeration.option]
    omega

theorem map (ha : a.Fits R k) (f : α → β) (hf : Function.Bijective f) :
    (a.map f hf).Fits R (k+1) := by
  have hn := next ha.base k
  have hx := ha.count
  have ht := ha.cost
  constructor
  · exact ha.base
  · simp only [Enumeration.map,List.length_map]
    omega
  · simp only [Enumeration.map]
    omega

theorem filterMap (ha : a.Fits R k) (f : α → Option β)
    (inj : ∀ x y b, f x = some b → f y = some b → x = y) (onto : ∀ b, ∃ x, f x = some b) :
    (a.filterMap f inj onto).Fits R (k+1) := by
  have hn := next ha.base k
  have hx := ha.count
  have ht := ha.cost
  constructor
  · exact ha.base
  · exact (List.length_filterMap_le _ _).trans (by omega)
  · simp only [Enumeration.filterMap]
    omega

end Fits
end IntervalSums.Enumeration
