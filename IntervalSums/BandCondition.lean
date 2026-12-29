/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandBalance
public import IntervalSums.MultiLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Further requests after exposing the verification transcript

H is the fixed verification set. A further request K uses H ∪ K.
An observation may inspect the entire descriptor on H and every reply
on the retained pivot paths. We work with the original masses, including
zero-mass observations. No division or extension to a full law is needed.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C I : Type} {q : I → ℕ}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {H K J : Finset (Fin x.size)} (L : Rows C x s b U D)
    (t : Seed U hU) (F : Scale x m a b s) (P : ∀ K, D K → Fin x.size → Rule d)

structure Observation {x : Requests}
    (H : Finset (Fin x.size)) (s b U : ℕ) (D : Finset (Fin x.size) → Type) where
  test : D H → Replies x.size (walks s b) U → ℝ
  pos : ∀ u z, 0 ≤ test u z
  visible : ∀ u z y, y ∈ completions (viewSlots x s b U H) z → test u y = test u z

def Rows.Coherent : Prop :=
  (∀ K : Finset (Fin x.size), K.card ≤ s → ∀ u : D K, L.forget (Subset.refl _) u = u) ∧
  ∀ {A B C : Finset (Fin x.size)} (h : A ⊆ B) (k : B ⊆ C), C.card ≤ s →
    ∀ u : D C, L.forget h (L.forget k u) = L.forget (Subset.trans h k) u

namespace Observation
variable (E : Observation H s b U D)

theorem room (hh : H.card ≤ s) (hk : K.card ≤ s - H.card) : (H ∪ K).card ≤ s := by
  have := card_union_le H K
  omega

def keep (K : Finset (Fin x.size)) (u : D (H ∪ K)) (z : Replies x.size (walks s b) U) :=
  E.test (L.forget (show H ⊆ H ∪ K from subset_union_left) u) z

def weight (K : Finset (Fin x.size)) (u : D (H ∪ K)) (z : Replies x.size (walks s b) U) :=
  wt L t F P (H ∪ K) u z * E.keep L K u z

theorem nonneg (K : Finset (Fin x.size)) (u : D (H ∪ K)) (z : Replies x.size (walks s b) U) :
    0 ≤ E.weight L t F P K u z := mul_nonneg (wt_nonneg ..) (E.pos ..)

def rows := FiberLaw.outcomes (E.weight L t F P) (E.nonneg L t F P)
  (fun K u z => proxy x (P (H ∪ K) u) t m z)

def project (L : Rows C x s b U D) (H : Finset (Fin x.size)) {K J : Finset (Fin x.size)}
    (sub : K ⊆ J) (v : D (H ∪ J)) : D (H ∪ K) :=
  L.forget (union_subset_union (Subset.refl _) sub) v

theorem keep_eq (hc : L.Coherent) (sub : K ⊆ J) (hj : (H ∪ J).card ≤ s)
    (v : D (H ∪ J)) (z y : Replies x.size (walks s b) U)
    (hy : y ∈ completions (viewSlots x s b U (H ∪ K)) z) :
    E.keep L J v y = E.keep L K (project L H sub v) z := by
  unfold keep project
  rw [hc.2 _ _ hj]
  apply E.visible
  apply mem_completions.mpr
  intro i hi
  exact mem_completions.mp hy i (mem_product.mpr ⟨mem_product.mpr
    ⟨x.kept_mono subset_union_left (mem_product.mp (mem_product.mp hi).1).1,
      mem_univ _⟩,mem_univ _⟩)

theorem restricted (hc : L.Coherent) (hp : Local L P)
    (sub : K ⊆ J) (hj : (H ∪ J).card ≤ s) (u : D (H ∪ K))
    (z : Replies x.size (walks s b) U) :
    (∑ v with project L H sub v = u,
      ∑ y ∈ completions (viewSlots x s b U (H ∪ K)) z, E.weight L t F P J v y) =
      ∑ y ∈ completions (viewSlots x s b U (H ∪ K)) z, E.weight L t F P K u y := by
  let Q := completions (viewSlots x s b U (H ∪ K)) z
  have sm (v : D (H ∪ J)) (hv : project L H sub v = u) :
      (∑ y ∈ Q, E.weight L t F P J v y) =
        (∑ y ∈ Q, wt L t F P (H ∪ J) v y) * E.keep L K u z := by
    rw [sum_mul]
    exact sum_congr rfl fun y hy => by rw [weight,E.keep_eq L hc sub hj v z y hy,hv]
  rw [sum_congr rfl (fun v hv => sm v (mem_filter.mp hv).2), ← sum_mul]
  have h := mass_restrict L t F P hp (union_subset_union (Subset.refl H) sub) hj u z
  unfold project
  rw [h,sum_mul]
  exact sum_congr rfl fun y hy => by
    rw [weight,keep,keep,E.visible _ z y (by
      refine mem_completions.mpr fun i hi => mem_completions.mp hy i ?_
      exact mem_product.mpr ⟨mem_product.mpr
        ⟨x.kept_mono subset_union_left (mem_product.mp (mem_product.mp hi).1).1,
          mem_univ _⟩,mem_univ _⟩)]

theorem deletion (hc : L.Coherent) (hp : Local L P) (hh : H.card ≤ s) :
    FiberLaw.Deletes (s - H.card) (project L H) (E.rows L t F P) := by
  let e (K) (z y : Replies x.size (walks s b) U) :=
    ∀ j ∈ viewSlots x s b U (H ∪ K), y j = z j
  have he (K) : Equivalence (e K) :=
    ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,fun h g j hj => (g j hj).trans (h j hj)⟩
  apply FiberLaw.deletes_of_partition e he
  · intro K J sub hj u z
    have eq (dec : DecidablePred (e K z)) :
        @Finset.filter _ (e K z) dec univ = completions (viewSlots x s b U (H ∪ K)) z := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_completions,e]
    simp only [eq]
    exact E.restricted L t F P hc hp sub (room hh hj) u z
  intro K J sub hj u v hv z y hy i hi
  have h := hp (union_subset_union (Subset.refl H) sub) (room hh hj) v
  unfold project at hv
  rw [hv] at h
  exact same (m := m) (x := x) (s := s) (b := b) (K := H ∪ K) (z := z) (y := y) t h (mem_completions.mpr hy) i (x.subset_kept _ (mem_union_right _ hi))

def family (hc : L.Coherent) (hp : Local L P) (hs : Sorted x m s P) (hh : H.card ≤ s) :
    Multi.Family x.leftOf (fun K => K.card ≤ s - H.card) where
  μ := FiberLaw.μ (E.rows L t F P)
  consistent := fun sub _ hj => FiberLaw.consistent (E.deletion L t F P hc hp hh) sub hj
  ordered := by
    intro K hk
    refine FiberLaw.supports (E.rows L t F P) K ?_
    intro u z _ i hi j hj hij
    exact (hs _ (room hh hk) u).proxy_mono t F (room hh hk) z i
      (x.subset_kept _ (mem_union_right _ hi)) j (x.subset_kept _ (mem_union_right _ hj)) hij

def total := ∑ u, ∑ z, wt L t F P H u z * E.test u z

theorem total_mass (hc : L.Coherent) (hp : Local L P) (hs : Sorted x m s P) (hh : H.card ≤ s) :
    ((E.family L t F P hc hp hs hh).μ ∅).avg (fun _ => 1) = E.total L t F P := by
  refine (FiberLaw.avg (E.rows L t F P) ∅ (fun _ => 1)).trans ?_
  have h (J : Finset (Fin x.size)) (sub : H ⊆ J) (he : J = H) :
      (∑ u, ∑ z, wt L t F P J u z * E.test (L.forget sub u) z) = E.total L t F P := by
    subst J
    simp only [total,hc.1 _ hh]
  simp only [rows,FiberLaw.outcomes,Law.avg,mul_one,weight,keep]
  exact h _ subset_union_left (union_empty H)

theorem joint [Fintype I] (T : Multi.Thresholds x.leftOf q) (hc : L.Coherent)
    (hp : Local L P) (hs : Sorted x m s P) (hh : H.card ≤ s)
    (hcap : H.card + 2 * Fintype.card I ≤ s) :
    ∃ V : Law (Label q),
      moments V = Multi.momentAt T (E.family L t F P hc hp hs hh) ∧
      V.avg (fun _ => 1) = E.total L t F P := by
  have fit : Multi.Fits T (fun K => K.card ≤ s - H.card) := by
    intro y K h
    exact (card_le_card h).trans ((T.tests.neighbors_card y).trans (by omega))
  obtain ⟨V,hv,he⟩ := Multi.joint T (E.family L t F P hc hp hs hh) fit
  exact ⟨V,hv,he.trans (E.total_mass L t F P hc hp hs hh)⟩

end Observation
end
end IntervalSums.Comparison.Pivot.Band
