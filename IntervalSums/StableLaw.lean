/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ResizeValid
public import IntervalSums.BandTable
public import IntervalSums.PivotBalance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common transcript sums across different edge and tuple budgets

Use one reference allocation for the marks retained on an edge.
A tuple can have a different allocation, even one whose total walk
budget is smaller. On valid transcripts their extra slots are forced.
Consequently all tuples can use the same sum over the edge transcripts,
and conservation of stable record masses implies conservation of
every observation of the retained proxy values.
-/
namespace IntervalSums.Comparison.Pivot.Band.CrossBudget
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s a' b' s' : ℕ} {hU : 0 < U} {x : Requests}
    {C : Type} {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {K : Finset (Fin x.size)} (t : Seed U hU) (F : Scale x m a b s)
    (G : Scale x m a' b' s') (hk : K.card ≤ s) (hg : K.card ≤ s')
    (p : Fin x.size → Rule d)

def good := univ.filter (Valid t F hk p)

theorem compatible_resize (y : Replies x.size (walks s b) U) :
    Compatible x K K p p y (resize (walks s' b') y) :=
  ⟨fun _ _ _ => rfl, fun j _ _ u v h l => (resize_eq y j v u h.symm l).symm⟩

theorem resize_record (y : Replies x.size (walks s b) U) :
    stableRecord t F hk p y = stableRecord t G hg p (resize (walks s' b') y) := by
  have hc := (Stable.mem_visible.mp (stable_visible t F hk p y)).2.2
  exact (Stable.restrict_id hc).symm.trans
    (restrict_entry t G F hg hk (Subset.refl _) (resize_compatible (fun _ _ => rfl)))

include G hg in
theorem trim_record (y : Replies x.size (walks s b) U) :
    Stable.trim (walks s' b') (stableRecord t F hk p y) ∈ Band.visible x s' b' U K := by
  rw [resize_record t F G hk hg p y]
  exact Stable.trim_visible (stable_visible ..)

variable (L : Rows C x s' b' U D) (P : ∀ K, D K → Fin x.size → Rule d)
    (u : D K) (f : (Fin x.size → ℝ) → ℝ)

def read (r : Stable.Entry x.size (steps U)) :=
  L.W.mass (L.entry K u (Stable.trim (walks s' b') r))

include hk hg in
theorem reindex (hf : ∀ x₁ x₂, (∀ i ∈ K, x₁ i = x₂ i) → f x₁ = f x₂) :
    (measures L t G P K u).avg f =
      ∑ y ∈ good t F hk (P K u), read L u (stableRecord t F hk (P K u) y) *
        f (proxy x (P K u) t m y) := by
  let p := P K u
  change (∑ z, wt L t G P K u z * f (proxy x p t m z)) = _
  have sub : good t G hg p ⊆ univ := subset_univ _
  rw [← sum_subset sub]
  · symm
    refine sum_bij' (fun y _ => resize (walks s' b') y)
      (fun z _ => resize (walks s b) z) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,valid_resize t F G hk hg p y (mem_filter.mp hy).2⟩
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,valid_resize t G F hg hk p z (mem_filter.mp hz).2⟩
    · intro y hy
      exact resize_back t F G hk hg p y (mem_filter.mp hy).2
    · intro z hz
      exact resize_back t G F hg hk p z (mem_filter.mp hz).2
    intro y hy
    have hv := valid_resize t F G hk hg p y (mem_filter.mp hy).2
    have eq := hf _ _ (fun i hi => same t F G hk hg (compatible_resize p y)
      (x.subset_kept K hi) (x.subset_kept K hi))
    rw [resize_record t F G hk hg p y,eq]
    unfold Valid at hv
    simp only [read,stableRecord,Stable.trim_extend,wt,dif_pos hg,Padding.pack,p,if_pos hv]
  intro z hz h
  have hn : ¬ Valid t G hg p z := fun hv => h (mem_filter.mpr ⟨hz,hv⟩)
  unfold Valid at hn
  simp only [wt,dif_pos hg,Padding.pack,show P K u = p from rfl,if_neg hn,L.hz,zero_mul]

variable {S J : Type} [DecidableEq S] [Fintype J] {grammar : System S J} {i : S}
    {s₁ b₁ a₁ : J → ℕ} (H : ∀ j, Scale x m (a₁ j) (b₁ j) (s₁ j))
    (M : ∀ j, Rows C x (s₁ j) (b₁ j) U D)

include F hk in
/-- The reference edge record must be available at every tuple. All
other information at a tuple is summed out by its local equations. -/
theorem balance (cap : ∀ j, K.card ≤ s₁ j)
    (hf : ∀ x₁ x₂, (∀ i ∈ K, x₁ i = x₂ i) → f x₁ = f x₂)
    (hb : ∀ r ∈ Stable.visible x s b U K,
      (∀ j, Stable.trim (walks (s₁ j) (b₁ j)) r ∈ Band.visible x (s₁ j) (b₁ j) U K) →
      Conserved grammar i (fun j => read (M j) u r)) :
    Conserved grammar i (fun j => (measures (M j) t (H j) P K u).avg f) := by
  let X := good t F hk (P K u)
  have he (j : J) : (measures (M j) t (H j) P K u).avg f =
      ∑ y : X, read (M j) u (stableRecord t F hk (P K u) y.val) *
        f (proxy x (P K u) t m y.val) := by
    rw [reindex t F (H j) hk (cap j) (M j) P u f hf]
    exact sum_subtype X (p := fun y => y ∈ X) (fun _ => Iff.rfl) _
  simp_rw [he]
  classical
  exact combine (fun (y : X) j => read (M j) u (stableRecord t F hk (P K u) y.val))
    (fun y => f (proxy x (P K u) t m y.val))
    (fun y => hb _ (stable_visible ..) (fun j =>
      trim_record t F (H j) hk (cap j) (P K u) y.val))

include F hk in
/-- Each tuple may also read additional marks before it forgets the
extra descriptors. Only the common edge request needs a balance law. -/
theorem balance_after_deletion (request : J → Finset (Fin x.size)) (sub : ∀ j, K ⊆ request j)
    (cap : ∀ j, (request j).card ≤ s₁ j) (loc : ∀ j, Local (M j) P)
    (hf : ∀ x₁ x₂, (∀ i ∈ K, x₁ i = x₂ i) → f x₁ = f x₂)
    (hb : ∀ r ∈ Stable.visible x s b U K,
      (∀ j, Stable.trim (walks (s₁ j) (b₁ j)) r ∈ Band.visible x (s₁ j) (b₁ j) U K) →
      Conserved grammar i (fun j => read (M j) u r)) :
    Conserved grammar i (fun j =>
      ∑ v with (M j).forget (sub j) v = u, (measures (M j) t (H j) P (request j) v).avg f) := by
  have he (j) := deletion (M j) t (H j) P (loc j) (sub j) (cap j) u f hf
  simp_rw [he]
  exact balance t F hk P u f H M (fun j => (card_le_card (sub j)).trans (cap j)) hf hb

end
end IntervalSums.Comparison.Pivot.Band.CrossBudget
