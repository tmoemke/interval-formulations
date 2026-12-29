/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceNetwork

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Corollary 18. Retaining a fixed fraction of service

The condition on the smallest capacity makes the uniformly scaled
incidence feasible at capacities reduced by d. Integral decomposition
gives a law on subsets. Mixing these laws conditionally on the path and
the original served set preserves the whole path law, and scales the
service and reward coordinates together. The smaller-capacity optimum
is bounded below without sampling or running a rounding algorithm.
-/

namespace IntervalSums.Service
open Finset Flow
noncomputable section

variable {I A : Type} [Fintype I] {n d : ℕ} {a b : I → ℕ} {u : ℕ → ℕ}
    {y : I → Bool} {η : ℝ}

/-- The fixed-path case of Corollary 18. -/
theorem thin (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (hy : Fits n a b u y) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (d : ℝ) ≤ η * u j) :
    ∃ L : Law (I → Bool), L.Normal ∧
      L.Supports (fun z => z ≤ y ∧ Fits n a b (fun j => u j - d) z) ∧
      ∀ i, L.avg (fun z => bit (z i)) = (1-η) * bit (y i) := by
  apply integral_services (x := fun i => (1-η) * bit (y i)) hab hbn
  · intro i
    cases y i <;> simp [bit,unitCap,hη',hη]
  intro j hj hjn
  have hh := hd j hj hjn
  have hdj : d ≤ u j := by
    have hu : η * (u j : ℝ) ≤ (u j : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg (u j) : (0:ℝ) ≤ _)
    exact_mod_cast hh.trans hu
  rw [Nat.cast_sub hdj]
  calc
    _ = (1-η) * load a b y j := by simp [amount,load,mul_sum,mul_ite]
    _ ≤ (1-η) * (u j : ℝ) :=
      mul_le_mul_of_nonneg_left (hy j hj hjn) (sub_nonneg.mpr hη')
    _ ≤ _ := by linarith

private theorem avg_mul (L : Law A) (f : A → ℝ) (r : ℝ) :
    L.avg (fun a => f a * r) = L.avg f * r := by
  simp only [Law.avg,sum_mul,mul_assoc]

/-- Joint thinning. In particular take f = 1 for the service probabilities,
or f = the reward of request i on that path for the reward coordinates. -/
theorem thin_law {P : A → (I → Bool) → Prop}
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (d : ℝ) ≤ η * u j)
    (closed : ∀ p y z, P p y → z ≤ y → P p z)
    (M : Law (A × (I → Bool))) (hm : M.Normal)
    (hs : M.Supports (fun z => P z.1 z.2 ∧ Fits n a b u z.2)) :
    ∃ N : Law (A × (I → Bool)), N.Normal ∧
      N.Supports (fun z => P z.1 z.2 ∧ Fits n a b (fun j => u j - d) z.2) ∧
      (∀ f : A → ℝ, N.avg (fun z => f z.1) = M.avg (fun z => f z.1)) ∧
      (∀ (i : I) (f : A → ℝ),
        N.avg (fun z => bit (z.2 i) * f z.1) =
          (1-η) * M.avg (fun z => bit (z.2 i) * f z.1)) := by
  classical
  have H (w : M.Ω) : ∃ L : Law (I → Bool), 0 < M.weight w →
      L.Normal ∧ L.Supports (fun z => z ≤ (M.draw w).2 ∧ Fits n a b (fun j => u j - d) z) ∧
      ∀ i, L.avg (fun z => bit (z i)) = (1-η) * bit ((M.draw w).2 i) := by
    by_cases hw : 0 < M.weight w
    · obtain ⟨L,hL⟩ := thin hab hbn (hs w hw).2 hη hη' hd
      exact ⟨L,fun _ => hL⟩
    exact ⟨Law.empty _, fun h => (hw h).elim⟩
  choose L hL using H
  let K := fun w => (L w).map (fun z => ((M.draw w).1,z))
  have hsum : ∑ w, M.weight w = 1 := by simpa [Law.Normal,Law.avg] using hm
  refine ⟨Law.mix M.weight M.nonneg K, Law.mix_normal _ _ _ hsum ?_,
    Law.mix_support _ _ _ ?_,?_,?_⟩
  · intro w hw
    exact (hL w hw).1
  · intro w hw s h
    obtain ⟨hz,hfit⟩ := (hL w hw).2.1 s h
    exact ⟨closed _ _ _ (hs w hw).1 hz,hfit⟩
  · intro f
    rw [Law.mix_avg]
    conv_rhs => unfold Law.avg
    apply sum_congr rfl
    intro w _
    rcases (M.nonneg w).eq_or_lt with he|hp
    · rw [← he,zero_mul,zero_mul]
    rw [show (K w).avg (fun z => f z.1) = f (M.draw w).1 from
      (L w).avg_const (hL w hp).1 (f (M.draw w).1)]
  · intro i f
    rw [Law.mix_avg]
    conv_rhs => unfold Law.avg
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    rcases (M.nonneg w).eq_or_lt with he|hp
    · rw [← he,zero_mul,zero_mul,mul_zero]
    change M.weight w * (L w).avg (fun z => bit (z i) * f (M.draw w).1) = _
    rw [avg_mul,(hL w hp).2.2 i]
    ring

/-- Some smaller-capacity service set achieves the scaled reward, even
for signed rewards, for the same fixed path. -/
theorem thin_reward (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (hy : Fits n a b u y) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (d : ℝ) ≤ η * u j) (r : I → ℝ) :
    ∃ z, z ≤ y ∧ Fits n a b (fun j => u j - d) z ∧
      (1-η) * (∑ i, bit (y i) * r i) ≤ ∑ i, bit (z i) * r i := by
  classical
  obtain ⟨L,hn,hs,hm⟩ := thin hab hbn hy hη hη' hd
  let R := fun z : I → Bool => ∑ i, bit (z i) * r i
  have hR : L.avg R = (1-η) * R y := by
    unfold R
    rw [L.avg_sum (fun i z => bit (z i) * r i),mul_sum]
    apply sum_congr rfl
    intro i _
    rw [avg_mul,hm,mul_assoc]
  let S := univ.filter (fun w => 0 < L.weight w)
  have he : S.Nonempty := by
    by_contra he
    have hz : L.avg (fun _ => 1) = 0 := by
      apply sum_eq_zero
      intro w _
      have h := (L.nonneg w).eq_or_lt.resolve_right
        (fun h => he ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
      rw [← h,zero_mul]
    exact zero_ne_one (hz.symm.trans hn)
  obtain ⟨w,hw,hmax⟩ := S.exists_max_image (fun w => R (L.draw w)) he
  obtain ⟨hle,hfit⟩ := hs w (mem_filter.mp hw).2
  refine ⟨L.draw w,hle,hfit,?_⟩
  change (1-η) * R y ≤ R (L.draw w)
  rw [← hR]
  exact (L.avg_mono (g := fun _ => R (L.draw w)) (fun v hv =>
    hmax v (mem_filter.mpr ⟨mem_univ _,hv⟩))).trans_eq (L.avg_const hn _)

end
end IntervalSums.Service
