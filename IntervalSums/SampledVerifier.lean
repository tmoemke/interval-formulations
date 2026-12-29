/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SampledSource
public import IntervalSums.PhysicalVerifier
public import IntervalSums.MarkRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering a pooled single-mark equation at its verifiers

Fix one source header and one pivot. A verifying tuple specifies the
retained name and coordinate. Its unnormalized single-mark entry must
give the number read there. Sampling need only recover the total mass
of this tuple. Different occurrences over the tuple need not have the
same subdivision elsewhere.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Flow Decorated
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Cell}
    {J I V : Type} [Fintype J] [Fintype I] [Fintype V] {z : J → ℕ → ℝ} {g : J → ℝ}
    (W : ∀ j, Witness (z j) D a d f (perfect a).size (g j) c)
    (hz : ∀ j, Monotone (z j)) (α r : I → ℝ)
    (σ : J → Seed U hU → ℝ)
    (i : Fin (perfect a).size) (t : Seed U hU)

abbrev Name (a D f : ℕ) := LeafName (perfect a).size D f

/-- Only tuples with the specified source header have a name. -/
structure Verifiers (test : V → Prop) (coord : V → ℝ)
    (π : J → V) (name : V → Option (Name a D f)) (mass : V → ℝ) : Prop where
  reached : ∀ j, test (π j)
  retained : ∀ j, name (π j) = some ((W j).leaf (hz j) i)
  physical : ∀ j, coord (π j) = z j ((perfect a).orderAt 0 i)
  tuples : ∀ v, test v → (name v).isSome → (∑ j with π j = v, σ j t) = mass v

variable {W hz σ i t} {test : V → Prop} {coord : V → ℝ}
    {π : J → V} {name : V → Option (Name a D f)} {mass : V → ℝ}

theorem Verifiers.raw (H : Verifiers W hz σ i t test coord π name mass)
    (l : Name a D f) (y : Number d) (b : V → ℝ)
    (hv : ∀ v, test v → b v =
      if name v = some l ∧ l.readRaw c d (coord v) = y then mass v else 0) :
    sampledMass W hz σ l i t y = ∑ v with test v, b v := by
  let E (v : V) := name v = some l ∧ l.readRaw c d (coord v) = y
  have event (j : J) : E (π j) ↔ (W j).leaf (hz j) i = l ∧ (W j).value (hz j) i = y := by
    unfold E
    rw [H.retained,H.physical,Option.some.injEq]
    by_cases h : (W j).leaf (hz j) i = l
    · rw [← h]
      rfl
    simp [h]
  rw [sampledMass, sum_filter, ← sum_fiberwise_of_maps_to
    (g := π) (t := univ.filter test) (fun j _ => mem_filter.mpr ⟨mem_univ _, H.reached j⟩)]
  refine sum_congr rfl fun v h => ?_
  rw [hv v (mem_filter.mp h).2]
  have sub (j) (hj : j ∈ univ.filter (fun j => π j = v)) :
      (if (W j).leaf (hz j) i = l ∧ (W j).value (hz j) i = y then σ j t else 0) =
        if E v then σ j t else 0 := by
    simp only [← event j,(mem_filter.mp hj).2]
  rw [sum_congr rfl sub]
  by_cases he : E v
  · have hs : (name v).isSome := by rw [he.1]; rfl
    simp only [if_pos he, H.tuples v (mem_filter.mp h).2 hs]
    exact (if_pos he).symm
  simp only [if_neg he,sum_const_zero]
  exact (if_neg he).symm

end
end IntervalSums.Anchor.Subdivision.Witness
