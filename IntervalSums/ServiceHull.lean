/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceThin
public import IntervalSums.Lift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Projection of a finite law

Zero-weight samples need not satisfy the side constraints, even if the
underlying distribution is supported on valid solutions.
-/

namespace IntervalSums.Service
open Finset Flow Lift
noncomputable section

variable {X D I : Type}

theorem mean_mem (L : Law X) (hn : L.Normal)
    {P : X → Prop} (hs : L.Supports P) (e : X → D → ℝ) (v : X → I → ℝ) :
    ((fun d => L.avg (fun x => e x d)),(fun i => L.avg (fun x => v x i))) ∈
      convexHull ℝ (Set.range fun x : {x // P x} => (e x.val,v x.val)) := by
  let s := univ.filter (fun w => 0 < L.weight w)
  have he : ∑ w ∈ s, L.weight w = 1 := by
    have hu : ∑ w, L.weight w = 1 := by simpa [Law.Normal,Law.avg] using hn
    exact (sum_filter_of_ne (fun w _ hw => (L.nonneg w).lt_of_ne (Ne.symm hw))).trans hu
  let f := fun w => (e (L.draw w),v (L.draw w))
  have hg : ∑ w ∈ s, L.weight w • f w = ∑ w, L.weight w • f w := by
    apply sum_filter_of_ne
    intro w _ hw
    exact (L.nonneg w).lt_of_ne (fun h => hw (by rw [← h,zero_smul]))
  have h : ((fun d => L.avg (fun x => e x d)),(fun i => L.avg (fun x => v x i))) =
      ∑ w ∈ s, L.weight w • f w := by
    rw [hg]
    ext <;> simp [f,Law.avg,Prod.fst_sum,Prod.snd_sum,sum_apply]
  rw [h]
  apply (convex_convexHull ℝ _).sum_mem (fun w _ => L.nonneg w) he
  intro w hw
  exact subset_convexHull ℝ _ ⟨⟨L.draw w,hs w (mem_filter.mp hw).2⟩,rfl⟩

end
end IntervalSums.Service
