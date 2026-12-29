/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MultiLabels
public import IntervalSums.LabelTransport
public import IntervalSums.SamplingLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deleting or permuting slots in a threshold law

Inserting zeros into a cut leaves its requested keys and product of
tests unchanged. This gives exact agreement on sublists for arbitrary
representations of the moments. Addresses may repeat, including when a
random tuple of addresses is permuted.
-/
namespace IntervalSums.Labels.Multi
open Finset Flow Classical
noncomputable section

variable {P I J : Type} {q : I → ℕ} {ord : P → P → Prop} {allows : Finset P → Prop}
    (T : Thresholds ord q) (M : Family ord allows)

/-- Copy the threshold data for the selected addresses. -/
def Thresholds.pull (f : J → I) : Thresholds ord (q ∘ f) where
  positive j := T.positive (f j)
  key j := T.key (f j)
  ordered j := T.ordered (f j)
  cut := T.cut ∘ f

variable [Fintype I] [Fintype J] (e : J ↪ I)

theorem keys_pull (a : Cut (q ∘ e)) :
    (T.pull e).tests.keys a = T.tests.keys (insertZero e a) := by
  have he (j) : insertZero e a (e j) = a j := Fin.ext (inserted e a j)
  ext p
  rw [TestSystem.mem_keys,TestSystem.mem_keys]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,by rw [he]; exact hj⟩
  · rintro ⟨i,hi⟩
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [he] at hi
      exact ⟨j,hi⟩
    simp [insertZero,h,Thresholds.tests,Thresholds.read] at hi

theorem prod_pull (a : Cut (q ∘ e)) (x : P → ℝ) :
    (∏ j, (T.pull e).tests.value j (a j) x) =
      ∏ i, T.tests.value i (insertZero e a i) x := by
  rw [← prod_subset (subset_univ (univ.image e)) (by
    intro i _ hi
    have hn : ¬∃ j, e j = i := by simpa using hi
    simp [insertZero,hn,Thresholds.tests,Thresholds.value]),prod_image e.injective.injOn]
  refine prod_congr rfl fun j _ => ?_
  rw [show insertZero e a (e j) = a j from Fin.ext (inserted e a j)]
  rfl

theorem momentAt_pull (a : Cut (q ∘ e)) :
    momentAt (T.pull e) M a = momentAt T M (insertZero e a) := by
  rw [momentAt,momentAt,keys_pull]
  exact Law.avg_congr _ fun _ _ => prod_pull T e a _

/-- Deleting and reordering slots works for any two laws realizing
the corresponding joint tails, without normalization. -/
theorem sublist {V : Law (Label q)} {W : Law (Label (q ∘ e))}
    (hv : moments V = momentAt T M) (hw : moments W = momentAt (T.pull e) M)
    (f : Label (q ∘ e) → ℝ) :
    V.avg (fun x => f (delete e x)) = W.avg f := by
  have hm (a) : moments W a = moments V (insertZero e a) := by
    rw [hv,hw,momentAt_pull]
  rw [← inversion V,← inversion W]
  exact Labels.sublist (from_law V) (from_law W) hm f

/-- A sublist of an admissible tuple still meets the same budgets. -/
theorem fits_pull (h : Fits T allows) : Fits (T.pull e) allows := by
  intro x K hk
  let y : Label q := fun i => if hi : ∃ j, e j = i then
    ⟨(x hi.choose).val,(x hi.choose).isLt.trans_eq (congrArg q hi.choose_spec)⟩
    else ⟨0,T.positive i⟩
  have he (j) : y (e j) = x j := by
    have hj : ∃ k, e k = e j := ⟨j,rfl⟩
    apply Fin.ext
    simp only [y,dif_pos hj]
    rw [e.injective hj.choose_spec]
  refine h y K (Subset.trans hk ?_)
  intro p hp
  rcases mem_union.mp hp with ha|hb
  · obtain ⟨j,hj⟩ := (T.pull e).tests.mem_keys.mp ha
    exact mem_union_left _ (T.tests.mem_keys.mpr ⟨e j,by rw [he]; exact hj⟩)
  · obtain ⟨j,hj⟩ := (T.pull e).tests.mem_keys.mp hb
    exact mem_union_right _ (T.tests.mem_keys.mpr ⟨e j,by rw [he]; exact hj⟩)

section Addresses
variable {X : Type} {n : ℕ} (A : Thresholds ord (fun _ : X => n))
    (K : (I → X) → Law (I → Fin n))
    (hk : ∀ x, moments (q := fun _ : I => n) (K x) = momentAt (A.pull x) M)

include hk in
/-- Sampling the same addresses in a different order just reorders the labels. -/
theorem permutes : Sample.Permutes K := by
  intro p x f
  exact sublist (A.pull x) M p.toEmbedding (V := K x) (W := K (x ∘ p)) (hk x) (hk (x ∘ p)) f

include hk in
theorem exchangeable [DecidableEq I] (w : Law X) :
    Sample.Exchangeable ((w.iid I).bind K) id :=
  Sample.labeled_exchangeable w K (permutes M A K hk)

include hk in
/-- The singleton law depends only on the address in that slot. -/
theorem singleton (single : X → Law (Unit → Fin n))
    (hs : ∀ x, moments (q := fun _ : Unit => n) (single x) =
      momentAt (A.pull (fun _ : Unit => x)) M)
    (x : I → X) (i : I) (f : Fin n → ℝ) :
    (K x).avg (fun z => f (z i)) = (single (x i)).avg (fun z => f (z ())) := by
  let u : Unit ↪ I := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  exact sublist (A.pull x) M u (V := K x) (W := single (x i)) (hk x) (hs (x i))
    (fun z => f (z ()))

include hk in
/-- Uniformly selecting a slot after independent address draws gives the
same average as drawing one address and reading its singleton label. -/
theorem labeled_terminal [DecidableEq I] [Nonempty I] (w : Law X) (hw : w.Normal)
    (single : X → Law (Unit → Fin n))
    (hs : ∀ x, moments (q := fun _ : Unit => n) (single x) =
      momentAt (A.pull (fun _ : Unit => x)) M) (f : Fin n → ℝ) :
    ((w.iid I).bind K).avg (fun z => (Law.uniform I).avg (fun i => f (z i))) =
      (w.bind (fun x => (single x).map (fun z => z ()))).avg f :=
  Sample.labeled_terminal w K _ (singleton M A K hk single hs) hw f

end Addresses
end
end IntervalSums.Labels.Multi
