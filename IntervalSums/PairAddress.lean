/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairInputs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted address laws on a physical split

A computation keeps a fixed group of addresses. Each physical interval
restricts this group by the cut of the address. Distinct addresses at
the same cut remain distinct atoms. Slots in a list of total weight
zero are padded by a constant so that all conditional laws are normal.
The padding contributes zero to every weighted identity.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Flow Finset
noncomputable section

variable {n : ℕ} {A S J D X : Type}

structure PairAddress (P : Instance n A S J D) (X : Type) where
  w : D → ℝ
  keep : D → Prop
  label : D → X
  empty : X

namespace PairAddress
variable {P : Instance n A S J D} (B : PairAddress P X)

/-- The physical interval is half open and may include the final cut. -/
def active (lo hi : ℕ) (d : D) : Prop :=
  B.keep d ∧ lo ≤ (P.addr d).cut.val ∧ (P.addr d).cut.val < hi

def entry (lo hi : ℕ) (d : D) : ℝ :=
  if B.active lo hi d then |B.w d| else 0

theorem entry_nonneg (lo hi : ℕ) (d : D) : 0 ≤ B.entry lo hi d := by
  unfold entry
  split <;> simp

theorem entry_split (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) (d : D) :
    B.entry lo hi d = B.entry lo mid d + B.entry mid hi d := by
  by_cases hk : B.keep d
  · simp only [entry, active, hk, true_and]
    split_ifs <;> first | omega | simp
  · simp [entry, active, hk]

variable [Fintype D]

def total (lo hi : ℕ) : ℝ := ∑ d, B.entry lo hi d

theorem total_nonneg (lo hi : ℕ) : 0 ≤ B.total lo hi :=
  sum_nonneg fun d _ => B.entry_nonneg lo hi d

theorem total_split (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    B.total lo hi = B.total lo mid + B.total mid hi := by
  simp only [total, B.entry_split lo mid hi h₁ h₂, sum_add_distrib]

theorem total_empty (lo hi : ℕ) (h : hi ≤ lo) : B.total lo hi = 0 := by
  apply sum_eq_zero
  intro d _
  exact if_neg (fun ha : B.active lo hi d => (h.trans ha.2.1).not_gt ha.2.2)

theorem total_singleton (lo : ℕ) :
    B.total lo (lo+1) = ∑ d, if B.keep d ∧ (P.addr d).cut.val = lo then |B.w d| else 0 := by
  unfold total entry active
  apply sum_congr rfl
  intro d _
  by_cases hk : B.keep d
  · simp only [hk, true_and]
    split_ifs <;> first | rfl | omega
  · simp [hk]

/-- Every address is sampled according to the magnitude of its coefficient.
A zero-weight list does not need an inhabitant of the address type. -/
def law (lo hi : ℕ) : Law X :=
  if hp : 0 < B.total lo hi then
    ⟨D, inferInstance, fun d => B.entry lo hi d / B.total lo hi,
      fun d => div_nonneg (B.entry_nonneg _ _ d) hp.le, B.label⟩
  else Law.pure B.empty

theorem law_zero (lo hi : ℕ) (h : B.total lo hi = 0) :
    B.law lo hi = Law.pure B.empty := by simp [law,h]

theorem law_normal (lo hi : ℕ) : (B.law lo hi).Normal := by
  unfold law Law.Normal
  split
  · rename_i hp
    simp only [Law.avg, mul_one, ← sum_div]
    exact div_self hp.ne'
  · simp

theorem law_support (lo hi : ℕ) (hp : 0 < B.total lo hi) :
    (B.law lo hi).Supports fun x => ∃ d, B.active lo hi d ∧ B.w d ≠ 0 ∧ B.label d = x := by
  rw [law, dif_pos hp]
  intro d hd
  change 0 < B.entry lo hi d / B.total lo hi at hd
  have he := (div_pos_iff_of_pos_right hp).mp hd
  unfold entry at he
  split at he
  · exact ⟨d, by assumption, abs_pos.mp he, rfl⟩
  · exact False.elim (lt_irrefl _ he)

theorem weighted (lo hi : ℕ) (f : X → ℝ) :
    B.total lo hi * (B.law lo hi).avg f = ∑ d, B.entry lo hi d * f (B.label d) := by
  rcases (B.total_nonneg lo hi).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    have h := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun d _ => B.entry_nonneg lo hi d)).mp hz.symm
    exact (sum_eq_zero fun d hd => by rw [h d hd, zero_mul]).symm
  rw [law, dif_pos hp]
  simp only [Law.avg, mul_sum, ← mul_assoc, mul_div_cancel₀ _ hp.ne']

/-- The probability of a child name is proportional to its total weight.
False names the left child and true the right. -/
def μ (lo mid hi : ℕ) : Law Bool :=
  if hp : 0 < B.total lo hi then
    ⟨Bool, inferInstance,
      fun b => (if b then B.total mid hi else B.total lo mid) / B.total lo hi,
      fun _ => div_nonneg (by split <;> apply total_nonneg) hp.le, id⟩
  else Law.pure false

def v (lo mid hi : ℕ) (b : Bool) : Law X :=
  if b then B.law mid hi else B.law lo mid

theorem v_normal (lo mid hi : ℕ) (b : Bool) : (B.v lo mid hi b).Normal := by
  unfold v
  split <;> apply law_normal

private theorem zero_left_right (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (hz : B.total lo hi = 0) : B.total lo mid = 0 ∧ B.total mid hi = 0 := by
  rw [B.total_split lo mid hi h₁ h₂] at hz
  constructor <;> linarith [B.total_nonneg lo mid, B.total_nonneg mid hi]

/-- Converts the conditional child average in the copying identity to
the sum of the two scaled list means, also on a zero-weight branch. -/
theorem μ_weighted (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) (f : Bool → ℝ) :
    B.total lo hi * (B.μ lo mid hi).avg f =
      B.total lo mid * f false + B.total mid hi * f true := by
  rcases (B.total_nonneg lo hi).eq_or_lt with hz | hp
  · obtain ⟨hl,hr⟩ := B.zero_left_right lo mid hi h₁ h₂ hz.symm
    simp [← hz, hl, hr]
  rw [μ, dif_pos hp]
  simp only [Law.avg, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, id_eq,
    mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  exact add_comm ..

theorem μ_normal (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    (B.μ lo mid hi).Normal := by
  rcases (B.total_nonneg lo hi).eq_or_lt with hz | hp
  · simp [μ, ← hz, Law.Normal]
  apply mul_left_cancel₀ hp.ne'
  rw [B.μ_weighted lo mid hi h₁ h₂, mul_one, mul_one, mul_one, B.total_split lo mid hi h₁ h₂]

theorem μ_support (lo mid hi : ℕ) (hp : 0 < B.total lo hi) :
    (B.μ lo mid hi).Supports fun b => 0 < if b then B.total mid hi else B.total lo mid := by
  rw [μ, dif_pos hp]
  intro b hb
  exact (div_pos_iff_of_pos_right hp).mp hb

theorem bind_avg (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) (f : X → ℝ) :
    ((B.μ lo mid hi).bind (B.v lo mid hi)).avg f = (B.law lo hi).avg f := by
  rw [Law.bind_avg]
  rcases (B.total_nonneg lo hi).eq_or_lt with hz | hp
  · have hl := (B.zero_left_right lo mid hi h₁ h₂ hz.symm).1
    simp [μ, ← hz, v, B.law_zero lo hi hz.symm, B.law_zero lo mid hl]
  apply mul_left_cancel₀ hp.ne'
  rw [B.μ_weighted lo mid hi h₁ h₂]
  simp only [v, if_true, Bool.false_eq_true, if_false, weighted,
    B.entry_split lo mid hi h₁ h₂, add_mul, sum_add_distrib]

theorem bind_iid [Fintype X] (lo mid hi : ℕ) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    {R Y : Type} [Fintype R] [DecidableEq R] (code : X → Y) (f : (R → Y) → ℝ) :
    ((((B.μ lo mid hi).bind (B.v lo mid hi)).map code).iid R).avg f =
      (((B.law lo hi).map code).iid R).avg f := by
  rw [← Law.iid_map, ← Law.iid_map]
  apply Law.eq_independent _ (fun _ => B.law lo hi)
  intro g
  exact (Law.independent_prod (fun _ : R => (B.μ lo mid hi).bind (B.v lo mid hi)) g).trans
    (prod_congr rfl fun i _ => B.bind_avg lo mid hi h₁ h₂ (g i))

/-- Specialization retaining the full address identity, with no assumption that
the set of query indices or the set of addresses is nonempty. -/
def ofGroup (P : Instance n A S J D) (w : D → ℝ) (group : J → Prop) :
    PairAddress P (Option D) where
  w := w
  keep d := group (P.addr d).index
  label := some
  empty := none

def signed (w : D → ℝ) (f : D → ℝ) : Option D → ℝ
  | none => 0
  | some d => if w d < 0 then -f d else f d

theorem signed_avg (P : Instance n A S J D) (w : D → ℝ) (group : J → Prop)
    (lo hi : ℕ) (f : D → ℝ) :
    let a := ofGroup P w group
    a.total lo hi * (a.law lo hi).avg (signed w f) =
      ∑ d, if a.active lo hi d then w d * f d else 0 := by
  dsimp only
  rw [weighted]
  apply sum_congr rfl
  intro d _
  unfold entry
  split
  · change |w d| * (if w d < 0 then -f d else f d) = w d * f d
    split
    · rename_i h
      rw [abs_of_neg h, neg_mul_neg]
    · rename_i h
      rw [abs_of_nonneg (not_lt.mp h)]
  · exact zero_mul _

end PairAddress
end
end IntervalSums.Upper.NamedKey.GridFit
