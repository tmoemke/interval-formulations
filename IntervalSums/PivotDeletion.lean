/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotFlow
public import IntervalSums.PivotLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deletion for the sparse pivot laws

A tuple can expose a set of selected pivots before all later requests.
Their ancestors are automatically included. The law of their guesses
is independent of the other pivots read. The two larger requests need
not fit together in a single table record.
-/
namespace IntervalSums.Comparison.Pivot
open Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C : Type}
    {W : Table C} {zero : C}
    {entry : Budget.Entry x.size (walks s b) (steps U) → C}
    {K L : Finset (Fin x.size)}

def viewSlots (x : Requests) (s b U : ℕ) (K : Finset (Fin x.size)) :
    Finset (Budget.Name x.size (walks s b) × Slot (steps U)) :=
  (x.kept K ×ˢ univ) ×ˢ univ

abbrev available (x : Requests) (s b U : ℕ) :=
  Budget.sparse x.size (walks s b) (picks s b) (Nat.clog 2 U) (steps U)

variable (B : Bins d m) (t : Seed U hU) (F : Scale x m a b s)

def probes (K : Finset (Fin x.size)) (hk : K.card ≤ s) :=
  (retain B t F K hk).ask (Nat.clog 2 U)

def guesses (x : Requests) (B : Bins d m) (t : Seed U hU)
    {R : ℕ} (z : Replies x.size R U) :=
  x.guess m (feedback x B t z)

theorem agree (hk : K.card ≤ s) (hl : L.card ≤ s) (sub : K ⊆ L)
    (z : Replies x.size (walks s b) U) :
    record (probes B t F L hl) (viewSlots x s b U K) z =
    record (probes B t F K hk) (viewSlots x s b U K) z := by
  funext i
  by_cases hi : i ∈ viewSlots x s b U K
  · have h1 := (mem_product.mp (mem_product.mp hi).1).1
    have h2 := x.kept_mono sub h1
    simp only [record,if_pos hi,probes,Budget.Cut.ask,Budget.active,mem_filter,retain,
      selected,if_pos h1,if_pos h2,Search.run,queries]
  · simp [record,hi]

theorem same_guesses {K : Finset (Fin x.size)} {y z : Replies x.size (walks s b) U}
    (hy : y ∈ completions (viewSlots x s b U K) z) :
    ∀ i ∈ K, guesses x B t y i = guesses x B t z i := by
  intro i hi
  have he (j) (hj : j ∈ x.kept K) (r) : feedback x B t y (j,r) = feedback x B t z (j,r) :=
    feedback_congr x B t _ (fun u => mem_completions.mp hy ((j,r),u)
      (by simp [viewSlots,hj]))
  exact (x.shared (K := K) (L := K) (M := K) (Subset.refl _) (Subset.refl _)
    0 m _ _ he i (x.subset_kept K hi)).2.2

def distribution (B : Bins d m) (t : Seed U hU) (F : Scale x m a b s) (W : Table C)
    (zero : C) (entry : Budget.Entry x.size (walks s b) (steps U) → C)
    (L : Finset (Fin x.size)) (hl : L.card ≤ s) : Law (Fin x.size → ℕ) where
  Ω := Replies x.size (walks s b) U
  finite := inferInstance
  weight z := W.mass (Padding.pack 0 entry zero (record (probes B t F L hl) univ z))
  nonneg _ := W.nonneg _
  draw := guesses x B t

theorem deletion (hz : W.mass zero = 0) (hw : Allows W entry (available x s b U))
    (hk : K.card ≤ s) (hl : L.card ≤ s) (sub : K ⊆ L)
    (z : Replies x.size (walks s b) U) :
    (∑ y ∈ completions (viewSlots x s b U K) z,
      W.mass (Padding.pack 0 entry zero (record (probes B t F L hl) univ y))) =
    W.mass (Padding.pack 0 entry zero (record (probes B t F K hk) (viewSlots x s b U K) z)) := by
  let c := retain B t F L hl
  rw [← agree B t F hk hl sub]
  exact Padding.marginal 0 hz hw (c.causal_ask _) c.decreases
    (c.cover_sparse (thin B t F L hl) _) (c.closed (closed B t F L K hl)) z

private theorem factor {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
    (s : Finset D) (p q f : (D → A) → ℝ)
    (he : ∀ z, (∑ y ∈ completions s z, p y) = ∑ y ∈ completions s z, q y)
    (hf : ∀ z y, y ∈ completions s z → f y = f z) :
    (∑ y, p y * f y) = ∑ y, q y * f y := by
  let k := fun (y : D → A) (i : ↥s) => y i
  rw [← sum_fiberwise univ k,← sum_fiberwise univ k]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : ∃ z, k z = a
  · obtain ⟨z,rfl⟩ := ha
    have hc : univ.filter (fun y => k y = k z) = completions s z := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_completions,k,funext_iff,Subtype.forall]
    rw [hc]
    exact (sum_congr rfl (fun y hy => congrArg (p y * ·) (hf z y hy))).trans
      ((sum_mul _ _ _).symm.trans ((congrArg (· * f z) (he z)).trans
        ((sum_mul _ _ _).trans (sum_congr rfl (fun y hy =>
          congrArg (q y * ·) (hf z y hy).symm)))))
  · push Not at ha
    simp [ha]

theorem consistent (hz : W.mass zero = 0) (hw : Allows W entry (available x s b U))
    (hk : K.card ≤ s) (hl : L.card ≤ s) (sub : K ⊆ L)
    (f : (Fin x.size → ℕ) → ℝ) (hf : ∀ y z, (∀ i ∈ K, y i = z i) → f y = f z) :
    (distribution B t F W zero entry L hl).avg f =
      (distribution B t F W zero entry K hk).avg f := by
  unfold Law.avg
  apply factor (viewSlots x s b U K)
  · intro z
    exact (deletion B t F hz hw hk hl sub z).trans
      (deletion B t F hz hw hk hk (Subset.refl _) z).symm
  · exact fun _ _ he => hf _ _ (same_guesses B t he)

end
end IntervalSums.Comparison.Pivot
