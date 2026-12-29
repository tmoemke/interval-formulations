/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PooledCell

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Single-mark equations for retained descriptors

The LP can index an equality by the original pivot number and its
retained name. The matching occurrences then give exactly the sum
needed by the pooled comparison argument. No other pivot is fixed.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells
open Classical Finset Batch Anchor.Search Requests Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {Z I C J : Type}
    [Nonempty Z] [Fintype I] [Fintype J] (G : Cells Z m d) (A : Admission x Z)
    (u : J → G.Descriptor A univ) (α r : I → ℝ)
    (F : Scale x m a b s) (hk : (univ : Finset (Fin x.size)).card ≤ s)
    (L : ∀ j, ∀ t : Seed U hU, SourceRaw C x s b d t (G.name A univ (u j)))
    (he : ∀ j, ∀ c ∈ G.used A (u j), G.first c + G.n c ≤ x.size)
    (c : Z)


def retainedMass (i : Fin x.size) (t : Seed U hU) (y : Number d) :=
  ∑ j with G.name A univ (u j) i = c, (L j t).W.mass ((L j t).single i y (blank _ _ _))

theorem pooled_at (j : G.Occ A u c) (i : Fin (G.n c)) (t : Seed U hU) (y : Number d) :
    G.pooled A u L he c t i y =
      G.retainedMass A u L c (G.markAt A u he c j i) t y := by
  let k := G.markAt A u he c j i
  have eq (b : J) : G.name A univ (u b) k = c ↔ c ∈ G.used A (u b) := by
    constructor
    · exact fun h => mem_image.mpr ⟨k,mem_univ k,h⟩
    intro h
    have e : k = G.markAt A u he c ⟨b,h⟩ i := G.markAt_eq A u he c _ _ _
    rw [e]
    exact G.enumerate_name A (u b) c h (he b c h) i
  unfold retainedMass
  rw [sum_subtype _ (p := fun b => c ∈ G.used A (u b)) (fun b => by
    simp only [mem_filter,mem_univ,true_and]; exact eq b)]
  exact sum_congr rfl fun b _ => by rw [G.markAt_eq A u he c b j i]

variable (σ : J → Seed U hU → ℝ)
    (hs : ∀ j t i, (∑ y, (L j t).W.mass ((L j t).single i y (blank _ _ _))) = σ j t)
    (t₀ : Seed U hU) [Fintype Z]

include hs he in
theorem retained_charge (hd : d+10 ≤ U) (hn : ∀ c, G.n c ≤ U) (hp : ∀ j, 0 ≤ σ j t₀)
    (hm : ∀ c i t y, G.retainedMass A u L c i t y = G.retainedMass A u L c i t₀ y) :
    (∑ t, ∑ j, ∑ z, ∑ k, G.loss A (u j) α r F hk (L j) t z k) ≤
      Fintype.card (Seed U hU) * (2 * (∑ j, σ j t₀) * Grid.total α) := by
  apply G.pooled_charge A u α r F hk L he σ hs t₀ hd hn hp
  intro c t
  funext i y
  cases isEmpty_or_nonempty (G.Occ A u c) with
  | inl h => simp [pooled]
  | inr h =>
    obtain ⟨j⟩ := h
    rw [G.pooled_at A u L he c j i t y, G.pooled_at A u L he c j i t₀ y]
    exact hm _ _ _ _

end
end IntervalSums.Comparison.Pivot.Band.Cells
