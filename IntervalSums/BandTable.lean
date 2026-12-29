/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandRestriction
public import IntervalSums.FiberPartition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deletion after exposing partial descriptors

For a set K of requested positions, D K describes just those positions
and their pivot ancestors. Empty descriptor types are allowed. A row is
indexed by such a descriptor and a probe record. The equations below
are imposed before choosing the objective, its quantiles or any search.

For a fixed descriptor on the smaller set, every extension gives exactly
the same request on the retained slots. First sum out the other probes
in each extension. Only then sum over the extensions.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Classical
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C : Type}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {K J : Finset (Fin x.size)}

/-- Local equations for one seed. Entries may also hold a fixed extra
raw request. The restriction equations involve only original records. -/
structure Rows (C : Type) (x : Requests) (s b U : ℕ)
    (D : Finset (Fin x.size) → Type) [∀ K, Fintype (D K)] where
  W : Table C
  zero : C
  hz : W.mass zero = 0
  forget : ∀ {K J}, K ⊆ J → D J → D K
  entry : ∀ K, D K → Budget.Entry x.size (walks s b) (steps U) → C
  legal : ∀ K, K.card ≤ s → ∀ u, Allows W (entry K u) (visible x s b U K)
  drop : ∀ {K J} (sub : K ⊆ J), J.card ≤ s → ∀ u : D K,
    ∀ r ∈ available x s b U, (∀ j ∉ viewSlots x s b U K, r j = none) →
    (∑ v with forget sub v = u, W.mass (entry J v r)) = W.mass (entry K u r)

variable (L : Rows C x s b U D) (t : Seed U hU) (F : Scale x m a b s)
    (P : ∀ K, D K → Fin x.size → Rule d)

def Local : Prop :=
  ∀ {K J : Finset (Fin x.size)} (sub : K ⊆ J), J.card ≤ s →
    ∀ v : D J, ∀ i ∈ x.kept K, P J v i = P K (L.forget sub v) i

def wt (K : Finset (Fin x.size)) (u : D K) (z : Replies x.size (walks s b) U) : ℝ :=
  if hk : K.card ≤ s then
    L.W.mass (Padding.pack 0 (L.entry K u) L.zero (record (readout t F (P K u) K hk) univ z))
  else 0

theorem wt_nonneg (K : Finset (Fin x.size)) (u : D K) (z : Replies x.size (walks s b) U) :
    0 ≤ wt L t F P K u z := by
  unfold wt
  split
  · exact L.W.nonneg _
  · exact le_rfl

def measures := FiberLaw.outcomes (wt L t F P) (wt_nonneg L t F P)
  (fun K u z => proxy x (P K u) t m z)

theorem mass_restrict (hp : Local L P) (sub : K ⊆ J) (hj : J.card ≤ s) (u : D K)
    (z : Replies x.size (walks s b) U) :
    (∑ v with L.forget sub v = u, ∑ y ∈ completions (viewSlots x s b U K) z, wt L t F P J v y) =
      ∑ y ∈ completions (viewSlots x s b U K) z, wt L t F P K u y := by
  have hk := (card_le_card sub).trans hj
  let r := record (readout t F (P K u) K hk) (viewSlots x s b U K) z
  have project (v : D J) (hv : L.forget sub v = u) :
      (∑ y ∈ completions (viewSlots x s b U K) z, wt L t F P J v y) =
      L.W.mass (Padding.pack 0 (L.entry J v) L.zero r) := by
    simp only [wt,dif_pos hj]
    exact restrict_mass t F L.hz (L.legal J hj v) hk hj sub
      (p := P J v) (q := P K u) (by rw [← hv]; exact hp sub hj v) z
  rw [sum_congr rfl (fun v hv => project v (mem_filter.mp hv).2)]
  have he : (∑ y ∈ completions (viewSlots x s b U K) z, wt L t F P K u y) =
      L.W.mass (Padding.pack 0 (L.entry K u) L.zero r) := by
    simp only [wt,dif_pos hk]
    exact restrict_mass t F L.hz (L.legal K hk u) hk hk (Subset.refl _)
      (p := P K u) (q := P K u) (fun _ _ => rfl) z
  rw [he]
  by_cases hv : Padding.valid 0 r
  · simp only [Padding.pack,if_pos hv]
    have hr : r ∈ Padding.family (available x s b U) :=
      (search (P K u) t F K hk).cover_sparse (thin _ _ _ _ _) _ _ _
    exact L.drop sub hj u _ (Padding.mem_family.mp hr) (confined t F hk z)
  simp [Padding.pack,hv,L.hz]

/-- The probability of every event specified by the smaller descriptor
and its visible proxy answers is recovered by deletion. -/
theorem deletion (hp : Local L P) :
    FiberLaw.Deletes s L.forget (measures L t F P) := by
  let e (K) (z y : Replies x.size (walks s b) U) :=
    ∀ j ∈ viewSlots x s b U K, y j = z j
  have he (K) : Equivalence (e K) :=
    ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,fun h g j hj => (g j hj).trans (h j hj)⟩
  apply FiberLaw.deletes_of_partition e he
  · intro K J sub hj u z
    have eq (dec : DecidablePred (e K z)) :
        @Finset.filter _ (e K z) dec univ = completions (viewSlots x s b U K) z := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_completions,e]
    simp only [eq]
    exact mass_restrict L t F P hp sub hj u z
  intro K J sub hj u v hv z y hy i hi
  have h := hp sub hj v
  rw [hv] at h
  exact same (m := m) (x := x) (s := s) (b := b) (K := K) (z := z) (y := y) t h (mem_completions.mpr hy) i (x.subset_kept K hi)

def law (hp : Local L P) : Labels.SparseLaw (Fin x.size) ℝ s :=
  FiberLaw.sparseLaw s L.forget (measures L t F P) (deletion L t F P hp)

theorem mass (hk : K.card ≤ s) (u : D K) :
    (measures L t F P K u).avg (fun _ => 1) = L.W.mass (L.entry K u (blank _ _ _)) := by
  let c := search (P K u) t F K hk
  simp only [measures,FiberLaw.outcomes,Law.avg,wt,dif_pos hk,mul_one]
  exact Padding.total 0 L.hz (L.legal K hk u) (c.causal_ask _) c.decreases
    (covered_visible (p := P K u) t F hk)

end
end IntervalSums.Comparison.Pivot.Band
