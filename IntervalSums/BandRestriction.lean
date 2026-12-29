/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restricting the comparisons to a smaller description

Only the rules on retained pivots have to agree. The two descriptions
can prescribe arbitrarily different bins for the other pivots.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
noncomputable section
open Classical

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests}
    {p q : Fin x.size → Rule d} (t : Seed U hU) (F : Scale x m a b s)
    {K J : Finset (Fin x.size)}

def readout (p : Fin x.size → Rule d) (K : Finset (Fin x.size)) (hk : K.card ≤ s) :=
  (search p t F K hk).ask (Nat.clog 2 U)

theorem agree (hk : K.card ≤ s) (hj : J.card ≤ s) (sub : K ⊆ J)
    (hp : ∀ i ∈ x.kept K, p i = q i) (z : Replies x.size (walks s b) U) :
    record (readout t F p J hj) (viewSlots x s b U K) z =
    record (readout t F q K hk) (viewSlots x s b U K) z := by
  have he (j) (hu : j ∈ x.kept K) (r) : feed x p t z (j,r) = feed x q t z (j,r) :=
    feed_eq (x := x) p t (j,r) (hp j hu) (fun _ => rfl)
  funext i
  by_cases hi : i ∈ viewSlots x s b U K
  · have h1 := (mem_product.mp (mem_product.mp hi).1).1
    have hh := x.shared (x.kept_mono sub) (Subset.refl _) 0 m
      (feed x p t z) (feed x q t z) he _ h1
    have hm := hh.2.1 i.1.2
    simp only [record,if_pos hi,readout,Budget.Cut.ask,Budget.active,mem_filter,search,
      hh.1,hp _ h1,hm,Search.run,queries]
  · simp [record,hi]

theorem same {z y : Replies x.size (walks s b) U}
    (hp : ∀ i ∈ x.kept K, p i = q i) (hy : y ∈ completions (viewSlots x s b U K) z) :
    ∀ i ∈ x.kept K, proxy x p t m y i = proxy x q t m z i := by
  intro i hi
  have he (j) (hj : j ∈ x.kept K) (r) : feed x p t y (j,r) = feed x q t z (j,r) :=
    feed_eq (x := x) p t (j,r) (hp j hj) (fun u => mem_completions.mp hy ((j,r),u)
      (by simp [viewSlots,hj]))
  have h := (x.shared (K := K) (L := K) (M := K) (Subset.refl _) (Subset.refl _)
    0 m _ _ he i hi).2.2
  unfold proxy
  rw [hp i hi]
  exact congrArg (q i).decode h

theorem confined (hk : K.card ≤ s) (z : Replies x.size (walks s b) U)
    (u : Budget.Name x.size (walks s b) × Slot (steps U)) (hu : u ∉ viewSlots x s b U K) :
    Padding.strip (record (readout t F p K hk) (viewSlots x s b U K) z) u = none := by
  simp [Padding.strip,record,hu]

/-- The table has to answer probes only for pivots whose descriptors
are present. Even on this support it suffices to admit sparse records. -/
def visible (x : Requests) (s b U : ℕ) (K : Finset (Fin x.size)) :=
  (available x s b U).filter (fun r => ∀ j ∉ viewSlots x s b U K, r j = none)

theorem covered_visible (hk : K.card ≤ s)
    (A : Finset (Budget.Name x.size (walks s b) × Slot (steps U)))
    (z : Replies x.size (walks s b) U) :
    record (readout t F p K hk) A z ∈ Padding.family (visible x s b U K) := by
  apply Padding.mem_family.mpr
  have hr : record (readout t F p K hk) A z ∈ Padding.family (available x s b U) :=
    (search p t F K hk).cover_sparse (thin _ _ _ _ _) _ _ _
  refine mem_filter.mpr ⟨Padding.mem_family.mp hr,?_⟩
  intro l hl
  have hn : l.1.1 ∉ x.kept K := fun h => hl (by simp [viewSlots,h])
  have ha : l.1 ∉ Budget.active (s*(b+2)^2) ((search p t F K hk).lengths z) := by
    simp [Budget.active,search,selected,hn]
  by_cases hm : l ∈ A <;>
    simp [Padding.strip,record,hm,readout,Budget.Cut.ask,ha]

theorem restrict_mass {C : Type} {W : Table C} {zero : C}
    {entry : Budget.Entry x.size (walks s b) (steps U) → C}
    (hz : W.mass zero = 0) (hw : Allows W entry (visible x s b U J))
    (hk : K.card ≤ s) (hj : J.card ≤ s) (sub : K ⊆ J)
    (hp : ∀ i ∈ x.kept K, p i = q i) (z : Replies x.size (walks s b) U) :
    (∑ y ∈ completions (viewSlots x s b U K) z,
      W.mass (Padding.pack 0 entry zero (record (readout t F p J hj) univ y))) =
    W.mass (Padding.pack 0 entry zero
      (record (readout t F q K hk) (viewSlots x s b U K) z)) := by
  let c := search p t F J hj
  rw [← agree t F hk hj sub hp]
  exact Padding.marginal 0 hz hw (c.causal_ask _) c.decreases
    (covered_visible (p := p) t F hj) (c.closed (closed p t F J K hj)) z

end
end IntervalSums.Comparison.Pivot.Band
