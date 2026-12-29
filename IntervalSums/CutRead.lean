/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutStrideLists
public import IntervalSums.CutVector

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a joint score from the dyadic counters

The second coordinate of an argument is false for the prefix of the
interval through the cut and true for the remaining suffix. All addresses
of a query use the same test failure count. The true and estimated scores
at one address use the same arc, including the fixed symbol at cut zero.
-/

namespace IntervalSums.CutRead

open CutStrideLists CutVector Finset
variable {X C I D A : Type}

/-- Count every failed equality in every coordinate. -/
def bad [Fintype C] (lev : C → I → ℕ) (l : ℕ) (a b : I → ℕ)
    (R : X → C → ℕ → ℕ) (z : X → C → ℕ → CutLists.Pair I) (x : X) (i : I) :=
  ∑ c, strideErrors (lev c) (fun t => 2 ^ min t l) a b (fun t => 2 ^ (t-l))
    (R x c) (z x c) i

noncomputable section

def truth (query : D → I) (j : D → ℕ) (a b : I → ℕ) (s : C → I → ℝ)
    (R : X → C → ℕ → ℕ) (x : X) (d : D) (u : C × Bool) :=
  let i := query d
  let r := R x u.1
  let count := if u.2 then r (b i) - r (j d) else r (j d) - r (a i)
  clip ((count : ℝ) / s u.1 i)

def estimate (query : D → I) (j : D → ℕ) (lev : C → I → ℕ) (l : ℕ)
    (s : C → I → ℝ) (z : X → C → ℕ → CutLists.Pair I) (x : X) (d : D) (u : C × Bool) :=
  let i := query d
  let p := z x u.1 (j d)
  let count := if u.2 then p.2 i else p.1 i
  clip (((2 ^ (lev u.1 i - l) * count : ℕ) : ℝ) / s u.1 i)

variable [Fintype C]

theorem zero_each {lev : C → I → ℕ} {l : ℕ} {a b : I → ℕ}
    {R : X → C → ℕ → ℕ} {z : X → C → ℕ → CutLists.Pair I} {x : X} {i : I}
    (h : bad lev l a b R z x i = 0) (c : C) :
    strideErrors (lev c) (fun t => 2 ^ min t l) a b (fun t => 2 ^ (t-l))
      (R x c) (z x c) i = 0 := by
  unfold bad at h
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h c (mem_univ c)

/-- The input error is uniform over both directions, all coordinates,
and every address of a query whose tests passed. -/
theorem read (query : D → I) (j : D → ℕ) (lev : C → I → ℕ) (l : ℕ) (a b : I → ℕ)
    (s : C → I → ℝ) (R : X → C → ℕ → ℕ) (z : X → C → ℕ → CutLists.Pair I)
    (score : D → A → (C × Bool → ℝ) → ℝ) (arc : X → D → A)
    (hj : ∀ d, a (query d) ≤ j d ∧ j d ≤ b (query d))
    (hmono : ∀ x c, CutCounters.Nondecreasing (R x c))
    (hs : ∀ c i, 0 < s c i)
    (hsmall : ∀ c i, lev c i ≤ l ∨ (2 : ℝ) ^ lev c i ≤ 2 * s c i)
    (hlarge : ∀ x c i, s c i ≤ (2 : ℝ) ^ lev c i ∨ R x c (b i) ≤ 2 ^ lev c i)
    (lip : ∀ d c r s t, 0 ≤ t →
      (∀ j, r j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ j, |r j - s j| ≤ t) → |score d c r - score d c s| ≤ t) :
    ReadBound query (bad lev l a b R z) (2 / 2^l)
      (fun x d => score d (arc x d) (truth query j a b s R x d))
      (fun x d => score d (arc x d) (estimate query j lev l s z x d)) := by
  refine of_lipschitz query _ score arc (truth query j a b s R) (estimate query j lev l s z)
    (by positivity) lip (fun _ _ _ => clip_mem _) (fun _ _ _ => clip_mem _) ?_
  rintro x d hz ⟨c,side⟩
  have he := dyadic_coordinate_error (hmono x c)
    (fun t => (z x c t).1 (query d)) (fun t => (z x c t).2 (query d))
    (hs c (query d)) (hsmall c (query d)) (hlarge x c (query d))
    (zero_each hz c) (hj d).1 (hj d).2
  cases side
  · exact he.1
  · exact he.2

end
end IntervalSums.CutRead
