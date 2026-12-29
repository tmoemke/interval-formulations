/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MultiLabels
public import IntervalSums.LabelTransport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coarsening thresholds in a common family

Each slot can use its own integer factor. A coarse cut and its
expansion in the fine grid read the very same set of keys. Thus their
joint tails agree without a larger request containing both grids.
-/
namespace IntervalSums.Labels.Multi
open Finset Flow Classical
noncomputable section

variable {P I : Type} {q r b : I → ℕ} {ord : P → P → Prop} {allows : Finset P → Prop}
    (T : Thresholds ord q) (R : Thresholds ord r) (M : Family ord allows)
    (trans : ∀ {p u v}, ord p u → ord u v → ord p v)
    (hb : ∀ i, 0 < b i) (he : ∀ i, q i = r i * b i)

namespace Thresholds

include trans in
theorem ordered_between (i : I) {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hk : k < q i) :
    ord (T.key i j hj (hjk.trans hk)) (T.key i k (hj.trans hjk) hk) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k
    · subst k
      exact T.ordered i j hj hk
    have h' : j < k := by omega
    exact trans (ih h' (Nat.lt_of_succ_lt hk)) (T.ordered i k (hj.trans h') hk)

/-- Take every b-th interior key within each slot. -/
def coarsen : Thresholds ord r where
  positive i := by
    have h := T.positive i
    rw [he i] at h
    exact Nat.pos_of_ne_zero fun hz => by simp [hz] at h
  key i j hj hu := T.key i (j * b i) (Nat.mul_pos hj (hb i))
    ((Nat.mul_lt_mul_of_pos_right hu (hb i)).trans_eq (he i).symm)
  ordered i j hj hu := T.ordered_between trans i (Nat.mul_pos hj (hb i))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (hb i))
    ((Nat.mul_lt_mul_of_pos_right hu (hb i)).trans_eq (he i).symm)
  cut := T.cut

end Thresholds

variable (hc : ∀ i, R.cut i = T.cut i)
    (hk : ∀ i j hj hu, R.key i j hj hu = T.key i (j * b i) (Nat.mul_pos hj (hb i))
      ((Nat.mul_lt_mul_of_pos_right hu (hb i)).trans_eq (he i).symm))

include hk in
theorem coarse_read (a : Cut r) (i : I) :
    R.read i (a i) = T.read i (expand he a i) := by
  by_cases h : 0 < (a i).val ∧ (a i).val < r i
  · have h' : 0 < (expand he a i).val ∧ (expand he a i).val < q i :=
      ⟨Nat.mul_pos h.1 (hb i),(Nat.mul_lt_mul_of_pos_right h.2 (hb i)).trans_eq (he i).symm⟩
    rw [Thresholds.read,Thresholds.read,dif_pos h,dif_pos h']
    exact congrArg some (hk i _ h.1 h.2)
  have h' : ¬ (0 < (expand he a i).val ∧ (expand he a i).val < q i) := by
    intro he'
    apply h
    by_cases hz : (a i).val = 0
    · simp [expand,hz] at he'
    refine ⟨Nat.pos_of_ne_zero hz,lt_of_not_ge fun hn => ?_⟩
    exact (not_lt_of_ge ((he i).trans_le (Nat.mul_le_mul_right _ hn))) he'.2
  rw [Thresholds.read,Thresholds.read,dif_neg h,dif_neg h']

variable [Fintype I]

include hk in
theorem coarse_keys (a : Cut r) :
    R.tests.keys a = T.tests.keys (expand he a) := by
  ext p
  simp only [TestSystem.mem_keys,Thresholds.tests,coarse_read T R hb he hk a]

include hk hc in
theorem coarse_moment (a : Cut r) :
    momentAt R M a = momentAt T M (expand he a) := by
  rw [momentAt,momentAt,coarse_keys T R hb he hk]
  apply Law.avg_congr
  intro j _
  refine prod_congr rfl fun i _ => ?_
  have hz : (expand he a i).val = 0 ↔ (a i).val = 0 := by
    simp [expand,(hb i).ne']
  simp only [Thresholds.tests,Thresholds.value,coarse_read T R hb he hk a,hc,hz]

variable {V : Law (Label q)} {W : Law (Label r)}

include hk hc in
/-- The fine law itself supplies a representation, without requiring
admissibility of the coarse neighboring requests. -/
theorem moments_coarsen (hv : moments V = momentAt T M) :
    moments (V.map (coarsen hb he)) = momentAt R M := by
  funext a
  rw [coarse_moment T R M hb he hc hk,← hv,moments,moments,Law.map_avg]
  apply V.avg_congr
  intro j _
  refine prod_congr rfl fun i _ => ?_
  simp [expand,coarsen,Nat.le_div_iff_mul_le (hb i)]

include hk hc in
/-- The averaged identity holds for any two representations, even
when the laws use different sample spaces and are unnormalized. -/
theorem coarser (hv : moments V = momentAt T M) (hw : moments W = momentAt R M)
    (f : Label r → ℝ) : V.avg (fun x => f (coarsen hb he x)) = W.avg f := by
  have h (a : Cut r) : moments W a = moments V (expand he a) := by
    rw [hw,hv,coarse_moment T R M hb he hc hk]
  refine Eq.trans (unique (R := law (from_law V)) (funext (recover (from_law V))).symm _) ?_
  exact (Labels.coarser hb he (from_law V) (from_law W) h f).trans
    (unique (funext (recover (from_law W))) _)

include trans in
theorem coarser_of_trans (hv : moments V = momentAt T M)
    (hw : moments W = momentAt (T.coarsen trans hb he) M) (f : Label r → ℝ) :
    V.avg (fun x => f (coarsen hb he x)) = W.avg f :=
  coarser T (T.coarsen trans hb he) M hb he (fun _ => rfl) (fun _ _ _ _ => rfl) hv hw f

end
end IntervalSums.Labels.Multi
