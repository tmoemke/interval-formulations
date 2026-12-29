/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandCondition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared observations in the state equations

The map to the descriptor on H is fixed by the state. Every incident
tuple tests the same event on H. After the test we can still conserve
every observable of the labels, including at a zero-mass state.
-/
namespace IntervalSums.Comparison.Pivot.Band.Observation
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {S J C I : Type} [DecidableEq S] [Fintype J]
    {G : System S J} {i : S}
    {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {q : I → ℕ}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {H K : Finset (Fin x.size)} (L : J → Rows C x s b U D)
    (t : Seed U hU) (F : Scale x m a b s) (P : ∀ K, D K → Fin x.size → Rule d)
    (E : Observation H s b U D) (hc : ∀ j, (L j).Coherent)
    (hp : ∀ j, Local (L j) P) (hs : Sorted x m s P) (hh : H.card ≤ s)
    (π : ∀ K : Finset (Fin x.size), D (H ∪ K) → D H)

include π in
theorem balanced_of_wt
    (he : ∀ j, (L j).forget (show H ⊆ H ∪ K from subset_union_left) = π K)
    (h : ∀ u z, Conserved G i (fun j => wt (L j) t F P (H ∪ K) u z)) :
    Multi.Balanced (fun j => E.family (L j) t F P (hc j) (hp j) hs hh) G i K := by
  intro f _
  let g (u : D (H ∪ K)) (z : Replies x.size (walks s b) U) :=
    E.test (π K u) z * f (proxy x (P (H ∪ K) u) t m z)
  have hc' := combine (G := G) (i := i)
    (fun u j => ∑ z, wt (L j) t F P (H ∪ K) u z * g u z) (fun _ => 1)
    (fun u => combine (fun z j => wt (L j) t F P (H ∪ K) u z)
      (g u) (h u))
  refine Eq.mpr (congrArg (Conserved G i) ?_) hc'
  funext j
  refine (FiberLaw.avg (E.rows (L j) t F P) K f).trans ?_
  simp only [rows,FiberLaw.outcomes,Law.avg,weight,keep,he,mul_assoc,mul_one,g]

include π in
theorem balanced (hk : K.card ≤ s - H.card)
    (he : ∀ j, (L j).forget (show H ⊆ H ∪ K from subset_union_left) = π K)
    (h : Balanced L G i (H ∪ K)) :
    Multi.Balanced (fun j => E.family (L j) t F P (hc j) (hp j) hs hh) G i K := by
  exact E.balanced_of_wt L t F P hc hp hs hh π he (wt_balance L t F P (room hh hk) h)

include π in
theorem avg_balance [Fintype I] (T : Multi.Thresholds x.leftOf q)
    (hcap : H.card + 2 * Fintype.card I ≤ s)
    (he : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → ∀ j,
      (L j).forget (show H ⊆ H ∪ K from subset_union_left) = π K)
    (h : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → Balanced L G i (H ∪ K))
    (V : J → Law (Label q))
    (hm : ∀ j, moments (V j) = Multi.momentAt T (E.family (L j) t F P (hc j) (hp j) hs hh))
    (f : Label q → ℝ) : Conserved G i (fun j => (V j).avg f) := by
  have fit : Multi.Fits T (fun K => K.card ≤ s - H.card) := by
    intro y K hk
    exact (card_le_card hk).trans ((T.tests.neighbors_card y).trans (by omega))
  exact Multi.avg_balance T _ fit (fun K hk =>
    E.balanced L t F P hc hp hs hh π hk (he K hk) (h K hk)) V hm f

end
end IntervalSums.Comparison.Pivot.Band.Observation
