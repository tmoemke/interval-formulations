/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportTable
public import IntervalSums.MixedSize
public import IntervalSums.AdaptiveCapTapes
public import IntervalSums.MachineVectorBudgetRational

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The binary decision between finite and maximum-norm reports
The integer q is zero for exact uniform reports. On the finite branch
its value is bounded by the binary digit count of n, even if a huge
finite exponent is supplied in binary. -/
namespace IntervalSums.ReportRaw.Raw
open Mixed Machine Machine.VectorLP Machine.VectorBudget
open Signed.Gram.Parameters
noncomputable section

variable {V G I : Type} {n : ℕ} [Fintype I] (p : Raw V G I n)

def selectedQ (r : Exponent) :=
  if finiteCase p.source (exponent r) then exponent r else 0

theorem admissible (r : Exponent) : MixedTransfer.admissible r (p.selectedQ r) := by
  intro hn
  unfold selectedQ at hn ⊢
  split
  next b =>
    cases r with
    | one => exact le_rfl
    | finite x _ => exact Nat.le_ceil x
    | infty => exact (hn (by rw [if_pos b]; rfl)).elim
  next b => exact (hn (if_neg b)).elim

theorem selectedQ_le (r : Exponent) :
    p.selectedQ r ≤ CutDyadic.height p.source.u := by
  unfold selectedQ
  split
  · exact q_le p.source.positive p.source.atMostOne ‹_›
  · exact Nat.zero_le _

theorem selected_bits (r : Exponent) :
    p.bits (p.selectedQ r) = widthAt (Fintype.card I) 1 n r p.source.ε := by
  have hw : p.bits (p.selectedQ r) = VectorLP.bits p.source r := by
    rw [VectorLP.bits_eq]
    unfold selectedQ bits
    by_cases hz : exponent r = 0
    · simp [hz]
    rw [if_neg hz]
    by_cases hu : finiteCase p.source (exponent r)
    · rw [if_pos hu,if_neg hz]
      exact (show W p.source (exponent r) = F p.source (exponent r) from if_pos hu).symm
    · rw [if_neg hu,if_pos rfl]
      exact (show W p.source (exponent r) = U p.source from if_neg hu).symm
  rw [hw,VectorLP.bits,Fintype.card_unit]
  rfl

theorem signed_bits :
    p.bits 1 = finiteWidth (Fintype.card I) 1 n 1 p.source.ε := by
  rw [bits,if_neg (by decide : 1 ≠ 0),F,Fintype.card_unit]
  rfl

variable {ι : Type} {R N : ι → ℕ} {x : ι → Tape}
    {U T J : ι → Type} [∀ i, Fintype (J i)]
    {a : (i : ι) → Raw (U i) (T i) (J i) (N i)}

theorem selectedQ_pt {r : ι → Exponent} (h : PT R x (fun i => (a i).input))
    (hr : PT R x (fun i => field (exponent (r i)))) :
    PT R x (fun i => ticks ((a i).selectedQ (r i))) := by
  have w := h.left
  have t := testPT (upto_pt w) (queries w) (dimension w) (epsilon w) hr
  have e : PT R x (fun i => field ((a i).selectedQ (r i))) := by
    apply (t.ite hr (PT.const h.input (field 0))).eq
    intro i
    unfold selectedQ finiteCase
    simp only [decide_eq_true_eq]
    split <;> rfl
  exact e.ticksNat ((upto_pt w).tickDigits.count_bound.mono
    (fun i => (a i).selectedQ_le (r i)))

theorem powerQ_pt (r : ι → Power) (h : PT R x (fun i => (a i).input))
    (hr : PT R x (fun i => ratField (GramLP.exponent (r i)))) :
    PT R x (fun i => ticks ((a i).selectedQ (r i).real)) :=
  selectedQ_pt h (power_pt r hr)

end
end IntervalSums.ReportRaw.Raw
