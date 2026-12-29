/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonAverage
public import IntervalSums.AnchorQuantile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted proxy charge at one refined group

Quantile bins are represented by integer thresholds on the raw
coordinates. The seed-averaged charge is at most twice the total
incidence weight times the common group mass.
-/

namespace IntervalSums.Comparison
open Finset Anchor.Quantile
noncomputable section

variable {d m U n : ℕ} {hU : 0 < U} {A X : Type} [Fintype A] [Fintype X]

def mismatch (α r : A → ℝ) (u v : ℝ) :=
  ∑ a, if u ≤ r a ↔ v ≤ r a then 0 else |α a|

theorem mismatch_le (α r : A → ℝ) (u v : ℝ) : mismatch α r u v ≤ Grid.total α := by
  apply sum_le_sum
  intro a _
  split
  · exact abs_nonneg _
  exact le_rfl

theorem mismatch_bin (α r : A → ℝ) (hn : 0 < n) {u v : ℝ}
    (h : bin α r n u = bin α r n v) :
    mismatch α r u v ≤ Grid.total α / n := by
  classical
  have he : ∀ x ∈ ({u,v} : Finset ℝ), bin α r n x = bin α r n v := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact h
    rw [mem_singleton.mp hx]
  apply le_trans _ (disagreement_union α r hn {u,v}
    (fun x hx y hy => (he x hx).trans (he y hy).symm))
  refine sum_le_sum fun a _ => ?_
  split
  · split <;> simp [abs_nonneg]
  rw [if_pos ⟨u,by simp,v,by simp,‹_›⟩]

structure Quantiles (α r : A → ℝ) (V : Number d → ℝ) (n m : ℕ) (B : Bins d m) : Prop where
  fewer : m < n
  exactBin : ∀ y, B.bin y = bin α r n (V y)
  representative : ∀ y, bin α r n (V (B.cut (B.bin y))) = bin α r n (V y)

theorem quantile_thresholds (α r : A → ℝ) {V : Number d → ℝ} (hV : Monotone V)
    (hn : 0 < n) : ∃ m, ∃ B : Bins d m, Quantiles α r V n m B := by
  let g (y : Number d) := bin α r n (V y)
  have hg : Monotone g := (bin_mono α r n).comp hV
  obtain ⟨m,B,hm,he,hr⟩ := realize g hg (m := n-1)
    (fun y => Nat.le_sub_one_of_lt (bin_lt α r hn _))
  refine ⟨m,B,by omega,fun y => congrFun he y,?_⟩
  intro y
  rw [he]
  exact hr y

namespace Clipped
variable {B : Bins d m} {t : Seed U hU} (z : Clipped B t n)

def charge (α r : A → ℝ) (V : Number d → ℝ) (i : Fin n) :=
  ∑ y, z.w i y * mismatch α r (V y) (V (B.cut (z.guess i)))

theorem charge_le {α r : A → ℝ} {V : Number d → ℝ}
    (hq : Quantiles α r V n m B) (i : Fin n) :
    z.charge α r V i ≤ (∑ y, z.w i y) * (Grid.total α / n) + z.error i * Grid.total α := by
  unfold charge error mass
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split
  · exact le_add_of_nonneg_of_le (mul_nonneg (z.pos _ _)
      (div_nonneg (Grid.total_nonneg α) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left (mismatch_le ..) (z.pos _ _))
  rename_i h
  rw [zero_mul,add_zero,← not_ne_iff.mp h]
  exact mul_le_mul_of_nonneg_left (mismatch_bin α r (by have := hq.fewer; omega)
    (hq.representative y).symm) (z.pos _ _)

theorem mean_charge (Z : ∀ t : Seed U hU, X → Clipped B t n) (w : Fin n → Number d → ℝ)
    (hd : d+10 ≤ U) (hn : n ≤ U) (hc : Common Z w) {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ i, ∑ y, w i y = M) {α r : A → ℝ} {V : Number d → ℝ}
    (hq : Quantiles α r V n m B) :
    (∑ t, ∑ x, ∑ i, (Z t x).charge α r V i) ≤
      Fintype.card (Seed U hU) * (2 * M * Grid.total α) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_le m |>.trans_lt hq.fewer)
  have he (t : Seed U hU) : ∑ x, ∑ i, ∑ y, (Z t x).w i y = (n:ℝ) * M := by
    rw [sum_comm]
    have hi (i) : ∑ x, ∑ y, (Z t x).w i y = M := by
      rw [sum_comm]
      simp_rw [hc t i,ht]
    simp [hi]
  apply (sum_le_sum (fun t _ => sum_le_sum (fun x _ =>
    sum_le_sum (fun i _ => (Z t x).charge_le hq i)))).trans
  simp only [sum_add_distrib,← sum_mul,he,sum_const,card_univ,nsmul_eq_mul]
  have hu := error_unit Z w hd hc hM ht hn (hq.fewer.le.trans hn)
  have eq : (n:ℝ) * M * (Grid.total α / n) = M * Grid.total α := by field_simp
  rw [mul_assoc (Fintype.card (Seed U hU) : ℝ) _,
    mul_assoc (Fintype.card (Seed U hU) : ℝ) (n*M) _,eq]
  linarith [mul_le_mul_of_nonneg_right hu (Grid.total_nonneg α)]

end Clipped

namespace Transcript
variable {B : Bins d m} {t : Seed U hU} (z : Transcript B t n)

def charge (α r : A → ℝ) (V : Number d → ℝ) (i : Fin n) :=
  ∑ y, z.w i y * mismatch α r (V y) (V (B.cut (z.guess i)))

theorem charge_le {α r : A → ℝ} {V : Number d → ℝ}
    (hq : Quantiles α r V n m B) (i : Fin n) :
    z.charge α r V i ≤ (∑ y, z.w i y) * (Grid.total α / n) + z.error i * Grid.total α :=
  z.toClipped.charge_le hq i

theorem mean_charge (Z : ∀ t : Seed U hU, X → Transcript B t n) (w : Fin n → Number d → ℝ)
    (hd : d+10 ≤ U) (hn : n ≤ U) (hc : Common Z w) {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ i, ∑ y, w i y = M) {α r : A → ℝ} {V : Number d → ℝ}
    (hq : Quantiles α r V n m B) :
    (∑ t, ∑ x, ∑ i, (Z t x).charge α r V i) ≤
      Fintype.card (Seed U hU) * (2 * M * Grid.total α) :=
  Clipped.mean_charge (fun t x => (Z t x).toClipped) w hd hn hc hM ht hq

end Transcript
end
end IntervalSums.Comparison
