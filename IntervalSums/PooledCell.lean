/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CellTranscript

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Pooling source occurrences by retained data

For one fixed header we allow every occurrence to have its own full
descriptor and every seed to give it a different mass. A single-mark
equation is needed only for the sum over occurrences sharing the
specified cell. The remaining cells can vary arbitrarily.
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

abbrev Occ := {j // c ∈ G.used A (u j)}

def markAt (j : G.Occ A u c) :=
  G.enumerate A (u j.val) c j.property (he j.val c j.property)

omit [Fintype J] in
/-- The mark identified by a local offset has the same original index
in every full descriptor in which this cell occurs. -/
theorem markAt_eq (j k : G.Occ A u c) (i : Fin (G.n c)) :
    G.markAt A u he c j i = G.markAt A u he c k i := by
  apply Fin.ext
  apply index_injective x (Nat.zero_le _) (by simp) (Nat.zero_le _) (by simp)
  simp only [markAt,enumerate_rank]

def pooled (t : Seed U hU) (i : Fin (G.n c)) (y : Number d) :=
  ∑ j : G.Occ A u c, (L j.val t).W.mass
    ((L j.val t).single (G.markAt A u he c j i) y (blank _ _ _))

def views (t : Seed U hU) (w : G.Occ A u c × Replies x.size (walks s b) U) :=
  G.localView A (u w.1.val) α r F hk (L w.1.val) c w.1.property
    (he w.1.val c w.1.property) t w.2

theorem pooled_eq (t : Seed U hU) (i : Fin (G.n c)) (y : Number d) :
    (∑ w, (G.views A u α r F hk L he c t w).w i y) = G.pooled A u L he c t i y := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => G.local_weight A (u j.val) α r F hk (L j.val)
    c j.property (he j.val c j.property) t i y

variable (σ : J → Seed U hU → ℝ)
    (hs : ∀ j t i, (∑ y, (L j t).W.mass ((L j t).single i y (blank _ _ _))) = σ j t)
    (t₀ : Seed U hU)

include hs in
theorem pooled_total (i : Fin (G.n c)) :
    (∑ y, G.pooled A u L he c t₀ i y) = ∑ j : G.Occ A u c, σ j.val t₀ := by
  unfold pooled
  rw [sum_comm]
  exact sum_congr rfl fun j _ => hs j.val t₀ _

include hs in
theorem pooled_cell (hd : d+10 ≤ U) (hn : G.n c ≤ U) (hp : ∀ j, 0 ≤ σ j t₀)
    (hm : ∀ t, G.pooled A u L he c t = G.pooled A u L he c t₀) :
    (∑ t, ∑ j : G.Occ A u c, ∑ z, ∑ k with G.name A univ (u j.val) k = c,
      G.loss A (u j.val) α r F hk (L j.val) t z k) ≤
      Fintype.card (Seed U hU) * (2 * (∑ j : G.Occ A u c, σ j.val t₀) *
        Grid.total (G.charges α r c)) := by
  have hw : Clipped.Common (G.views A u α r F hk L he c) (G.pooled A u L he c t₀) := by
    intro t i y
    rw [G.pooled_eq, hm t]
  have h := Clipped.mean_charge _ _ hd hn hw (sum_nonneg (fun j _ => hp j.val))
    (G.pooled_total A u L he c σ hs t₀) (G.quantiles (G.charges α r) (fun _ => r) c)
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  exact (G.local_charge A (u j.val) α r F hk (L j.val) c j.property
    (he j.val c j.property) t z).symm

variable [Fintype Z]

theorem sum_occ (g : Z → J → ℝ) :
    (∑ c, ∑ j : G.Occ A u c, g c j.val) =
      ∑ j, ∑ c ∈ G.used A (u j), g c j := by
  have eq (c) : (∑ j : G.Occ A u c, g c j.val) =
      ∑ j, if c ∈ G.used A (u j) then g c j else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (p := fun j => c ∈ G.used A (u j)) (fun j => by simp) (g c)).symm
  simp_rw [eq]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_filter]; simp

theorem pooled_split (t : Seed U hU) :
    (∑ j, ∑ z, ∑ k, G.loss A (u j) α r F hk (L j) t z k) =
      ∑ c, ∑ j : G.Occ A u c, ∑ z, ∑ k with G.name A univ (u j.val) k = c,
        G.loss A (u j.val) α r F hk (L j.val) t z k := by
  rw [G.sum_occ A u (fun c j =>
    ∑ z, ∑ k with G.name A univ (u j) k = c, G.loss A (u j) α r F hk (L j) t z k)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := G.used A (u j))]
  exact sum_congr rfl fun z _ =>
    (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi)
      (G.loss A (u j) α r F hk (L j) t z)).symm

include hs in
/-- In particular, the mass of a whole source tuple need not be common
across seeds. The right side uses the total source mass at any reference seed. -/
theorem pooled_charge (hd : d+10 ≤ U) (hn : ∀ c, G.n c ≤ U) (hp : ∀ j, 0 ≤ σ j t₀)
    (hm : ∀ c t, G.pooled A u L he c t = G.pooled A u L he c t₀) :
    (∑ t, ∑ j, ∑ z, ∑ k, G.loss A (u j) α r F hk (L j) t z k) ≤
      Fintype.card (Seed U hU) * (2 * (∑ j, σ j t₀) * Grid.total α) := by
  simp_rw [G.pooled_split A u α r F hk L]
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (fun c _ =>
    G.pooled_cell A u α r F hk L he c σ hs t₀ hd (hn c) hp (hm c))).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp_rw [mul_assoc, ← mul_sum, sum_mul]
  rw [G.sum_occ A u (fun c j => σ j t₀ * Grid.total (G.charges α r c))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun j _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (G.charges_le α r A (u j)) (hp j)

end
end IntervalSums.Comparison.Pivot.Band.Cells
