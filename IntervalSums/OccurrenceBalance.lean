/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowRenewal
public import IntervalSums.VerifierFibres

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A pointwise telescope on the occurrences of one tree

A subtree may have a nonzero incoming list. This term cancels against
its parent and only the incoming value at the root remains.
-/
namespace IntervalSums.Flow.Tree

variable {A : Type}

theorem subtree_telescope (T : Tree A) (f : A → ℝ) (g e b : Tree A → ℝ)
    (h : ∀ x ∈ T.subtrees,
      e x = f x.top - g x + (x.childSum b - b x)) :
    T.accumulate e = T.total f - T.accumulate g - b T := by
  induction T with
  | leaf a =>
    simpa [accumulate,total,childSum,top,sub_eq_add_neg] using
      h (.leaf a) (by simp [subtrees])
  | unary a x ih =>
    have ht := h (.unary a x) List.mem_cons_self
    have he := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [accumulate,ht,childSum,top,total,accumulate,he]
    ring
  | split a x y ih ih' =>
    have ht := h (.split a x y) List.mem_cons_self
    have he := ih (fun z hz => h z (List.mem_cons_of_mem _
      (List.mem_append.mpr (Or.inl hz))))
    have he' := ih' (fun z hz => h z (List.mem_cons_of_mem _
      (List.mem_append.mpr (Or.inr hz))))
    rw [accumulate,ht,childSum,top,total,accumulate,he,he']
    ring

/-- At the last occurrence there is no split payment. At the first
there is no incoming list. A computation may start and finish together. -/
theorem role_balance (live more : Prop) [Decidable live] [Decidable more]
    (depth : ℕ) (empirical actual kept sides copied : ℝ)
    (hc : live → more → copied = kept) :
    (if live then
      (if depth = 0 then empirical - actual else 0) +
        (if more then kept - empirical else 0)
     else 0) + (if live ∧ more then sides - copied else 0) =
    (if live ∧ ¬ more then empirical else 0) - (if live ∧ depth = 0 then actual else 0) +
      ((if live ∧ more then sides else 0) - (if live ∧ 0 < depth then empirical else 0)) := by
  by_cases hl : live
  · rcases Nat.eq_zero_or_pos depth with hd|hd <;> by_cases hm : more
    · simp [hl,hm,hd,hc hl hm]; ring
    · simp [hl,hm,hd]
    · simp [hl,hm,hd.ne',hd,hc hl hm]
    · simp [hl,hm,hd.ne',hd]
  · simp [hl]

end IntervalSums.Flow.Tree
