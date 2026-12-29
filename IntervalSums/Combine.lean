/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Experiment
public import Mathlib.Data.Finset.Sum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous reads from a joint table

To delete answers from a joint request, hold the right transcript fixed
and use the left marginalization equations, then reverse roles. The mass
is always looked up at a pair of codes. No independence is assumed.
The construction can be iterated for a finite collection of sources.
-/
namespace IntervalSums.Labels.Multi.Experiment
open Finset Flow Classical Comparison.Pivot
noncomputable section

variable {P Q C D : Type} (R : Experiment P C) (S : Experiment Q D)
    (w : C × D → ℝ)

def parallel : Experiment (P ⊕ Q) (C × D) where
  ord
    | .inl p, .inl p' => R.ord p p'
    | .inr q, .inr q' => S.ord q q'
    | _, _ => False
  allows K := R.allows K.toLeft ∧ S.allows K.toRight
  Ω K := R.Ω K.toLeft × S.Ω K.toRight
  finite _ := inferInstance
  code K z := (R.code K.toLeft z.1,S.code K.toRight z.2)
  factor K z := R.factor K.toLeft z.1 * S.factor K.toRight z.2
  pos _ _ := mul_nonneg (R.pos _ _) (S.pos _ _)
  value K z := Sum.elim (R.value K.toLeft z.1) (S.value K.toRight z.2)

/-- The inner evaluation is one section of the original table. -/
def both (A : Finset P) (B : Finset Q) (f : (P ⊕ Q → ℝ) → ℝ) :=
  ∑ z, R.mean (fun c => w (c,S.code B z)) A
    (fun x => f (Sum.elim x (S.value B z))) * S.factor B z

theorem read_both (K : Finset (P ⊕ Q)) (f : (P ⊕ Q → ℝ) → ℝ) :
    (R.parallel S).mean w K f = R.both S w K.toLeft K.toRight f := by
  simp only [both,mean,parallel,Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring

theorem interchange (A : Finset P) (B : Finset Q) (f : (P ⊕ Q → ℝ) → ℝ) :
    R.both S w A B f =
      ∑ y, S.mean (fun d => w (R.code A y,d)) B
        (fun x => f (Sum.elim (R.value A y) x)) * R.factor A y := by
  simp only [both,mean,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

def Sections : Prop :=
  (∀ c, 0 ≤ w c) ∧
  (∀ B, S.allows B → ∀ z, R.Good (fun c => w (c,S.code B z))) ∧
  (∀ A, R.allows A → ∀ y, S.Good (fun d => w (R.code A y,d)))

theorem good_parallel (h : R.Sections S w) : (R.parallel S).Good w where
  nonneg := h.1
  consistent := by
    intro K J sub hk hj f hf
    rw [read_both,read_both]
    trans R.both S w J.toLeft K.toRight f
    · refine sum_congr rfl fun z _ => congrArg (· * S.factor _ z) ?_
      apply (h.2.1 _ hk.2 z).consistent (toLeft_subset_toLeft sub) hk.1 hj.1
      intro x y he
      apply hf
      rintro (p|q) hi
      · exact he p (mem_toLeft.mpr hi)
      rfl
    rw [interchange,interchange]
    refine sum_congr rfl fun y _ => congrArg (· * R.factor _ y) ?_
    apply (h.2.2 _ hj.1 y).consistent (toRight_subset_toRight sub) hk.2 hj.2
    intro x u he
    apply hf
    rintro (p|q) hi
    · rfl
    exact he q (mem_toRight.mpr hi)
  ordered := by
    intro K hk z hz
    rcases z with ⟨y,z⟩
    change 0 < w (R.code K.toLeft y,S.code K.toRight z) *
      (R.factor K.toLeft y * S.factor K.toRight z) at hz
    rw [← mul_assoc] at hz
    have hr := pos_of_mul_pos_left hz (S.pos K.toRight z)
    rw [mul_right_comm] at hz
    have hs := pos_of_mul_pos_left hz (R.pos K.toLeft y)
    rintro (p|p) hp (q|q) hq ho
    · exact (h.2.1 _ hk.2 z).ordered _ hk.1 y hr p (mem_toLeft.mpr hp) q
        (mem_toLeft.mpr hq) ho
    · exact False.elim ho
    · exact False.elim ho
    exact (h.2.2 _ hk.1 y).ordered _ hk.2 z hs p (mem_toRight.mpr hp) q
      (mem_toRight.mpr hq) ho

/-- Joint labels, with their original unnormalized masses and state
equations. The hypotheses on table entries need hold only for requests
that fit the separate budgets. -/
theorem joint_balanced {I J A : Type} [Fintype I] [Fintype J] [DecidableEq A]
    {q : I → ℕ} (T : Thresholds (R.parallel S).ord q)
    (fit : Fits T (R.parallel S).allows)
    (M : J → C × D → ℝ) (h : ∀ j, R.Sections S (M j))
    (G : System A J) (i : A)
    (hc : ∀ K, (R.parallel S).allows K → ∀ z, Conserved G i
      (fun j => M j ((R.parallel S).code K z))) :
    ∃ V : J → Law (Label q),
      (∀ j, moments (V j) = momentAt T
        ((R.parallel S).family (M j) (good_parallel R S _ (h j)))) ∧
      (∀ j, (V j).avg (fun _ => 1) = (R.parallel S).mean (M j) ∅ (fun _ => 1)) ∧
      ∀ f : Label q → ℝ, Conserved G i (fun j => (V j).avg f) := by
  let L (j : J) := (R.parallel S).family (M j) (good_parallel R S _ (h j))
  choose V hm ht using fun j => joint T (L j) fit
  refine ⟨V,hm,ht,?_⟩
  exact avg_balance T L fit (fun K hk =>
    balanced (R.parallel S) M (fun j => good_parallel R S _ (h j)) K (hc K hk)) V hm

end
end IntervalSums.Labels.Multi.Experiment
