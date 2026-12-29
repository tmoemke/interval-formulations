/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MultiMismatch
public import IntervalSums.SamplingLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deterministic labels at a start

One interior threshold in one slot gives a single tail of the label
law. Zero mass of disagreement at each of these individual requests
forces the whole label vector on every positive draw. No common request
for all the thresholds is needed.
-/
namespace IntervalSums.Labels.Multi
open Finset Flow Classical
noncomputable section

variable {P I : Type} [Fintype I] {q : I → ℕ} {ord : P → P → Prop}
    {allows : Finset P → Prop} (T : Thresholds ord q) (M : Family ord allows)
    {V : Law (Label q)} {i : I} {n : ℕ}

theorem single_keys (hn : 0 < n) (hu : n < q i) :
    T.tests.keys (pairCut q i i n n) = {T.key i n hn hu} := by
  ext p
  rw [TestSystem.mem_keys,mem_singleton]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j = i
    · subst j
      simpa [pairCut,Thresholds.tests,Thresholds.read,level,min_eq_left hu.le,hn,hu,eq_comm] using hj
    simp [pairCut,h,Thresholds.tests,Thresholds.read] at hj
  rintro rfl
  exact ⟨i,by simp [pairCut,Thresholds.tests,Thresholds.read,level,min_eq_left hu.le,hn,hu]⟩

theorem single_allowed (hfit : Fits T allows) (hn : 0 < n) (hu : n < q i) :
    allows {T.key i n hn hu} := by
  rw [← single_keys T hn hu]
  exact allowed_keys T hfit _

theorem realized_mass (hm : moments V = momentAt T M) :
    V.avg (fun _ => 1) = (M.μ ∅).avg (fun _ => 1) := by
  have he := (congrFun hm (fun _ => 0)).trans (at_zero T M)
  have hz : tail (fun _ => 0 : Cut q) = fun _ => 1 := by funext x; simp [tail]
  simpa only [moments,hz] using he

/-- An interior threshold at a single slot can be read on any allowed
request containing its one key. This includes the case of one slot. -/
theorem single_moment (hfit : Fits T allows) (hm : moments V = momentAt T M)
    (hn : 0 < n) (hu : n < q i) {K : Finset P} (hk : allows K)
    (hp : T.key i n hn hu ∈ K) :
    V.avg (bit i n) = (M.μ K).avg (probe T i n) := by
  have hs : T.tests.keys (pairCut q i i n n) ⊆ K := by
    rw [single_keys T hn hu]
    exact singleton_subset_iff.mpr hp
  have he := (congrFun hm (pairCut q i i n n)).trans
    (momentAt_eq T M _ hs (allowed_keys T hfit _) hk)
  refine Eq.trans ?_ (he.trans ?_)
  · apply V.avg_congr
    intro u _
    unfold tail
    rw [prod_eq_single i]
    · simp [pairCut,bit]
    · intro j _ hj
      simp [pairCut,hj]
    · simp
  apply Law.avg_congr
  intro u _
  rw [prod_eq_single i]
  · simp [pairCut,Thresholds.tests,probe]
  · intro j _ hj
    simp [pairCut,hj,Thresholds.tests,Thresholds.value]
  · simp

private theorem abs_binary {X : Type} (L : Law X) (f : X → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    L.avg (fun x => |f x - c|) =
      if c = 0 then L.avg f else L.avg (fun _ => 1) - L.avg f := by
  rcases hc with rfl|rfl
  · rw [if_pos rfl]
    apply L.avg_congr
    intro u _
    rcases hf (L.draw u) with h|h <;> norm_num [h]
  rw [if_neg one_ne_zero,← Law.avg_sub]
  apply L.avg_congr
  intro u _
  rcases hf (L.draw u) with h|h <;> norm_num [h]

theorem start_disagreement (hfit : Fits T allows) (hm : moments V = momentAt T M)
    (y : Label q) (hn : 0 < n) (hu : n < q i) {K : Finset P} (hk : allows K)
    (hp : T.key i n hn hu ∈ K) :
    V.avg (fun x => |bit i n x - bit i n y|) =
      (M.μ K).avg (fun z => |probe T i n z - bit i n y|) := by
  have hb (x : Label q) : bit i n x = 0 ∨ bit i n x = 1 := by unfold bit; split <;> simp
  have hp' (z) : probe T i n z = 0 ∨ probe T i n z = 1 := by
    rw [probe_eq T i hn hu]
    split <;> simp
  have mass := (realized_mass T M hm).trans
    (M.consistent (empty_subset K) (hfit y ∅ (empty_subset _)) hk (fun _ => 1) (by intros; rfl))
  rw [abs_binary V _ hb (hb y),abs_binary (M.μ K) _ hp' (hb y),
    single_moment T M hfit hm hn hu hk hp,mass]

/-- A start certificate uses only one-dimensional disagreement masses. -/
def Fixed (y : Label q) : Prop :=
  ∀ i n (hn : 0 < n) (hu : n < q i), (M.μ {T.key i n hn hu}).avg
    (fun z => |probe T i n z - bit i n y|) = 0

theorem start_support (hfit : Fits T allows) (hm : moments V = momentAt T M)
    {y : Label q} (h : Fixed T M y) : V.Supports (fun x => x = y) := by
  intro u hu
  funext i
  have he (n : ℕ) (hn : 0 < n) (hi : n < q i) : bit i n (V.draw u) = bit i n y := by
    have hz := (start_disagreement T M hfit hm y hn hi
      (single_allowed T hfit hn hi) (mem_singleton_self _)).trans (h i n hn hi)
    have hle : V.weight u * |bit i n (V.draw u) - bit i n y| ≤ 0 := by
      rw [← hz]
      exact single_le_sum (f := fun z => V.weight z * |bit i n (V.draw z) - bit i n y|)
        (fun z _ => mul_nonneg (V.nonneg z) (abs_nonneg _)) (mem_univ u)
    by_contra hn'
    exact (mul_pos hu (abs_pos.mpr (sub_ne_zero.mpr hn'))).not_ge hle
  apply Fin.ext
  rcases lt_trichotomy (V.draw u i).val (y i).val with hl|hl|hl
  · have hs := he (y i).val (by omega) (y i).isLt
    simp [bit,level,not_le.mpr hl] at hs
  · exact hl
  have hs := he (V.draw u i).val (by omega) (V.draw u i).isLt
  simp [bit,level,not_le.mpr hl] at hs

/-- Pointwise agreement on supported draws of allowed requests implies
the certificate, even if some requests have total mass zero. -/
theorem fixed_of_tests (hfit : Fits T allows) {y : Label q}
    (h : ∀ K, allows K → (M.μ K).Supports (fun z =>
      ∀ i n (hn : 0 < n) (hu : n < q i), T.key i n hn hu ∈ K →
        probe T i n z = bit i n y)) :
    Fixed T M y := by
  intro i n hn hu
  let K : Finset P := {T.key i n hn hu}
  refine Eq.trans ((M.μ K).avg_congr (g := fun _ => 0) ?_) (by simp [Law.avg])
  intro u hp
  rw [h K (single_allowed T hfit hn hu) u hp i n hn hu (mem_singleton_self _),sub_self,abs_zero]

theorem joint_start (hfit : Fits T allows) {y : Label q} (h : Fixed T M y) :
    ∃ V : Law (Label q), moments V = momentAt T M ∧
      V.avg (fun _ => 1) = (M.μ ∅).avg (fun _ => 1) ∧ V.Supports (fun x => x = y) := by
  obtain ⟨V,hm,ht⟩ := joint T M hfit
  exact ⟨V,hm,ht,start_support T M hfit hm h⟩

/-- For a fixed label alphabet, independent address sampling at a start
therefore gives the product of the prescribed address labels. -/
theorem labeled_start {X : Type} [DecidableEq I] {k : ℕ}
    (w : Law X) (r : X → Fin k) (V : (I → X) → Law (I → Fin k))
    (T : (I → X) → Thresholds ord (fun _ : I => k)) (M : (I → X) → Family ord allows)
    (hfit : ∀ x, Fits (T x) allows) (hm : ∀ x, moments (V x) = momentAt (T x) (M x))
    (h : ∀ x, Fixed (T x) (M x) (r ∘ x)) (hn : ∀ x, ((M x).μ ∅).Normal)
    (f : (I → Fin k) → ℝ) :
    ((w.iid I).bind V).avg f = ((w.map r).iid I).avg f :=
  Sample.labeled_start w V r
    (fun x => start_support (T x) (M x) (hfit x) (hm x) (h x))
    (fun x => (realized_mass (T x) (M x) (hm x)).trans (hn x)) f

end
end IntervalSums.Labels.Multi
