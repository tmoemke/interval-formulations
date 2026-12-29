/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MovingCuts
public import IntervalSums.BandEnumeration
public import IntervalSums.SourceRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Error of all marks in one source description

Run one search with a shared seed and a single transcript. The table
provides one-mark marginals and, within each cell, ordered pair laws.
Summing the cell estimates charges each incidence at most once.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells
open Classical Finset Batch Anchor.Search Requests Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {Z I C : Type}
    [Nonempty Z] [Fintype I] (G : Cells Z m d) (A : Admission x Z)
    (u : G.Descriptor A univ) (α r : I → ℝ)
    (F : Scale x m a b s) (hk : (univ : Finset (Fin x.size)).card ≤ s)
    (L : ∀ t : Seed U hU, SourceRaw C x s b d t (G.name A univ u))
    (w : Fin x.size → Number d → ℝ) {M : ℝ}

def sourceRules := G.rules (G.charges α r) (fun _ => r) (G.name A) univ u

theorem proxy_image (t : Seed U hU) (z : Replies x.size (walks s b) U) (i : Fin x.size) :
    ∃ v, proxy x (G.sourceRules A u α r) t m z i = G.V (G.name A univ u i) v := by
  unfold proxy Rule.decode
  simp only [sourceRules,rules,rule,Function.comp_apply]
  exact ⟨_,rfl⟩

def loss (t : Seed U hU) (z : Replies x.size (walks s b) U) (i : Fin x.size) :=
  ∑ y, (L t).mass (G.sourceRules A u α r) F hk z i y *
    mismatch α r (G.V (G.name A univ u i) y) (proxy x (G.sourceRules A u α r) t m z i)

theorem cell_loss (c : Z) (hc : c ∈ G.used A u) (he : G.first c + G.n c ≤ x.size)
    (hd : d+10 ≤ U) (hn : G.n c ≤ U)
    (hw : ∀ t i y, (L t).W.mass ((L t).single i y (blank _ _ _)) = w i y)
    (hM : 0 ≤ M) (ht : ∀ i, ∑ y, w i y = M) :
    (∑ t, ∑ z, ∑ j with G.name A univ u j = c, G.loss A u α r F hk L t z j) ≤
      Fintype.card (Seed U hU) * (2 * M * Grid.total (G.charges α r c)) := by
  let e := G.enumerate A u c hc he
  have en : ∀ i, G.name A univ u (e i) = c := G.enumerate_name A u c hc he
  have h := G.mean_charge (G.charges α r) (fun _ => r) (G.name A) (G.visible A s)
    F hk u c e (fun i => x.subset_kept _ (mem_univ _)) en
    (fun j _ hj => G.enumerate_all A u c hc he j hj)
    (fun t => (L t).group e c en) (fun i => w (e i)) hd hn
    (fun t i y => hw t (e i) y) hM (fun i => ht (e i))
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
  rw [← G.sum_cell A u c hc he (G.loss A u α r F hk L t z)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  obtain ⟨v,hv⟩ := G.proxy_image A u α r t z (e i)
  rw [en i] at hv
  change (L t).mass (G.sourceRules A u α r) F hk z (e i) y *
    mismatch α r (G.V (G.name A univ u (e i)) y) (proxy x (G.sourceRules A u α r) t m z (e i)) =
    (L t).mass (G.sourceRules A u α r) F hk z (e i) y *
      mismatch (G.charges α r c) r (G.V c y) (proxy x (G.sourceRules A u α r) t m z (e i))
  rw [hv,en i,G.same_mismatch α r c y v]

/-- The factor 2 is independent of the number of cells, the number of
marks and the number of cuts. The sum over seeds is unnormalized. -/
theorem source_charge
    (he : ∀ c ∈ G.used A u, G.first c + G.n c ≤ x.size)
    (hd : d+10 ≤ U) (hn : ∀ c ∈ G.used A u, G.n c ≤ U)
    (hw : ∀ t i y, (L t).W.mass ((L t).single i y (blank _ _ _)) = w i y)
    (hM : 0 ≤ M) (ht : ∀ i, ∑ y, w i y = M) :
    (∑ t, ∑ z, ∑ j, G.loss A u α r F hk L t z j) ≤
      Fintype.card (Seed U hU) * (2 * M * Grid.total α) := by
  let f := G.loss A u α r F hk L
  have hh (t z) : (∑ c ∈ G.used A u, ∑ j with G.name A univ u j = c, f t z j) =
      ∑ j, f t z j :=
    sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi) _
  calc
    _ = ∑ c ∈ G.used A u, ∑ t, ∑ z,
        ∑ j with G.name A univ u j = c, f t z j := by
      rw [sum_comm (s := G.used A u)]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm (s := G.used A u)]
      exact sum_congr rfl fun z _ => (hh t z).symm
    _ ≤ ∑ c ∈ G.used A u,
        Fintype.card (Seed U hU) * (2 * M * Grid.total (G.charges α r c)) :=
      sum_le_sum fun c hc => G.cell_loss A u α r F hk L w c hc (he c hc) hd (hn c hc) hw hM ht
    _ ≤ _ := by
      rw [← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (G.charges_le α r A u) (by positivity)) (by positivity)

end
end IntervalSums.Comparison.Pivot.Band.Cells
