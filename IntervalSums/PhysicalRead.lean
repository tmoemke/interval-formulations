/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalJoint
public import IntervalSums.PhysicalAnswer
public import IntervalSums.StableSearch
public import IntervalSums.PointLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deterministic reads on a physical subdivision

Restrict the complete truthful transcript to any requested set and
resize its walk allocation. The retained answers are still truthful for
the restricted descriptor. The compressed code of this outcome has unit
mass, and testing an earlier observation multiplies the deterministic
proxy evaluation by the weight of that observation.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {m d U a b s a' b' s' : ℕ} {hU : 0 < U} {x : Requests}
    {K J H : Finset (Fin x.size)} {p q : Fin x.size → Rule d}
    (t : Seed U hU) (F : Scale x m a b s) (G : Scale x m a' b' s')
    {v : Fin x.size → Number d}

namespace CrossBudget

/-- Zero out deleted pivots, and use numerical walk indices on retained pivots. -/
def clip {R : ℕ} (x : Requests) (K : Finset (Fin x.size)) (n : ℕ)
    (y : Replies x.size R U) : Replies x.size n U := fun i =>
  if i.1.1 ∈ x.kept K then resize n y i else 0

theorem clip_visible {R : ℕ} (sub : H ⊆ K) (y : Replies x.size R U) :
    clip x K (walks s b) y ∈ completions (viewSlots x s b U H) (clip x H (walks s b) y) := by
  apply mem_completions.mpr
  intro i hi
  have he := (mem_product.mp (mem_product.mp hi).1).1
  simp only [clip,if_pos he,if_pos (x.kept_mono sub he)]

theorem clip_compatible {R R' : ℕ} {y : Replies x.size R' U}
    (hp : ∀ i ∈ x.kept K, p i = q i) : Compatible x K J p q (clip x K R y) y := by
  refine ⟨fun i hi _ => hp i hi,?_⟩
  intro i hi _ r l he u
  rw [clip,if_pos hi]
  exact resize_eq y i r l he u

def Certified (hk : K.card ≤ s) (p : Fin x.size → Rule d) (v : Fin x.size → Number d)
    (y : Replies x.size (walks s b) U) : Prop :=
  ∀ i, y i = (readout t F p K hk y i).elim 0 (truthful t (v i.1.1))

theorem certified_clip (hk : K.card ≤ s) (hj : J.card ≤ s') (sub : K ⊆ J)
    (hp : ∀ i ∈ x.kept K, p i = q i) {y : Replies x.size (walks s' b') U}
    (hy : Certified t G hj q v y) :
    Certified t F hk p v (clip x K (walks s b) y) := by
  have hc : Compatible x K J p q (clip x K (walks s b) y) y := clip_compatible hp
  rintro ⟨⟨i,r⟩,u⟩
  by_cases hi : i ∈ x.kept K
  · have hi' := x.kept_mono sub hi
    by_cases hr : r.val < walks s' b'
    · let l : Fin (walks s' b') := ⟨r.val,hr⟩
      rw [hc.reply i hi hi' r l rfl u,agree t F G hk hj hc hi hi' r l rfl u]
      exact hy _
    rw [extra t F G hk hj _ _ hi hi' r (le_of_not_gt hr) u]
    simp only [clip,if_pos hi,resize,dif_neg hr]
    rfl
  simp [clip,hi,readout,Budget.Cut.ask,Budget.active,search,selected]

include F G in
theorem proxy_clip (hk : K.card ≤ s) (hj : J.card ≤ s') (sub : K ⊆ J)
    (hp : ∀ i ∈ x.kept K, p i = q i) (y : Replies x.size (walks s' b') U)
    (i : Fin x.size) (hi : i ∈ x.kept K) :
    proxy x p t m (clip x K (walks s b) y) i = proxy x q t m y i :=
  same t F G hk hj (clip_compatible hp) hi (x.kept_mono sub hi)

end CrossBudget

variable {C : Type} {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    (P : ∀ K, D K → Fin x.size → Rule d)

theorem Honest.certified_wt (L : Honest Unit x s D) (hm : L.mass () = 1)
    (hk : K.card ≤ s) {y : Replies x.size (walks s b) U}
    (hy : CrossBudget.Certified t F hk (P K (L.desc () K hk)) v y) :
    wt (L.truthfulRows b t (fun _ => v)) t F P K (L.desc () K hk) y = 1 := by
  let r := record (readout t F (P K (L.desc () K hk)) K hk) univ y
  have hv : Padding.valid 0 r := by
    intro i u hu
    simp only [r,record,mem_univ,if_true,Option.some.injEq,Prod.mk.injEq] at hu
    rw [← hu.2,hy i,hu.1]
    rfl
  rw [wt,dif_pos hk,Padding.pack,if_pos hv]
  unfold Honest.truthfulRows
  rw [L.integral hm]
  apply if_pos
  refine ⟨⟨hk,rfl⟩,?_⟩
  intro i p a ha
  cases hq : readout t F (P K (L.desc () K hk)) K hk y i with
  | none => simp [Padding.strip,record,hq] at ha
  | some p' =>
    simp only [Padding.strip,record,mem_univ,if_true,hq,Option.some.injEq,Prod.mk.injEq] at ha
    rw [← ha.2,← ha.1,hy i,hq]
    rfl

namespace Indexed
variable (π : Projection x D) (L : Rows C x s b U D)

theorem code_weight (hk : K.card ≤ s) (u : D K) (y : Replies x.size (walks s b) U) :
    compress L (Observation.code (base π s b U) t F P K u y) = wt L t F P K u y := by
  simp only [Observation.code,wt,dif_pos hk,Padding.pack]
  split
  · exact compress_pack L hk u (Padding.mem_family.mp
      (covered_visible (p := P K u) t F hk univ y))
  exact L.hz.symm

private theorem point_sum {A : Type} [Fintype A] (w : A → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (a : A) (ha : w a = 1) (g : A → ℝ) :
    ∑ i, w i * g i = g a := by
  rw [← add_sum_erase _ _ (mem_univ a),ha,add_eq_left] at hs
  rw [sum_eq_single a]
  · rw [ha,one_mul]
  · intro j hj ne
    rw [(sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hs j (mem_erase.mpr ⟨ne,hj⟩),zero_mul]
  · simp

theorem mean_single (E : Observation H s b U D) (hk : (H ∪ K).card ≤ s)
    (hs : (∑ u, L.W.mass (L.entry (H ∪ K) u (blank _ _ _))) = 1)
    {u : D (H ∪ K)} {y : Replies x.size (walks s b) U}
    (hw : wt L t F P (H ∪ K) u y = 1) (g : (Fin x.size → ℝ) → ℝ) :
    (E.experiment (base π s b U) t F P).mean (compress L) K g =
      E.test (π (show H ⊆ H ∪ K from subset_union_left) u) y *
        g (proxy x (P (H ∪ K) u) t m y) := by
  let A := Σ _ : D (H ∪ K), Replies x.size (walks s b) U
  let w (a : A) := wt L t F P (H ∪ K) a.1 a.2
  have ht : ∑ i, w i = 1 := by
    rw [Fintype.sum_sigma,← hs]
    refine sum_congr rfl fun v _ => ?_
    simpa only [measures,FiberLaw.outcomes,Law.avg,mul_one] using mass L t F P hk v
  simp only [Multi.Experiment.mean,Observation.experiment,
    code_weight t F P π L hk,mul_assoc]
  exact point_sum w (fun _ => wt_nonneg ..) ht ⟨u,y⟩ hw
    (fun z => E.keep (base π s b U) K z.1 z.2 * g (proxy x (P (H ∪ K) z.1) t m z.2))

end Indexed
end
end IntervalSums.Comparison.Pivot.Band

namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Pivot.Band.CrossBudget Labels.Multi
noncomputable section

variable {z : ℕ → ℝ} {a D d f U s b : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)
    (t : Seed U hU) (F : Scale (perfect a) (perfect a).size a b s)
    {H K : Finset (Fin (perfect a).size)}
    (E : Observation H s b U ((header a D d f c).Data a (x := perfect a)))

def partialData (K : Finset (Fin (perfect a).size)) :=
  (profile a D d f c).forget (admitPaths a D d f c) (subset_univ K) (W.full hz)

def earlyWeight (y : Answers a U) : ℝ :=
  E.test (W.partialData hz H) (CrossBudget.clip (perfect a) H (walks s b) y)

variable {B : Type} [Fintype B] (α r : LeafName (perfect a).size D f → B → ℝ)

def cellPolicy (a D d f : ℕ) (c : Cell)
    (α r : LeafName (perfect a).size D f → B → ℝ) :=
  (profile a D d f c).rules α r ((profile a D d f c).name (admitPaths a D d f c))

theorem policy_restrict (K : Finset (Fin (perfect a).size))
    (i : Fin (perfect a).size) (hi : i ∈ (perfect a).kept K) :
    cellPolicy a D d f c α r K (W.partialData hz K) i =
      cellPolicy a D d f c α r univ (W.full hz) i :=
  congrArg ((profile a D d f c).rule α r)
    ((profile a D d f c).name_forget (admitPaths a D d f c)
      (subset_univ K) (W.full hz) i hi).symm

theorem clip_wt (hk : K.card ≤ s) {y : Answers a U}
    (hy : CrossBudget.Certified t (full_scale a) (full_cap a)
      (cellPolicy a D d f c α r univ (W.full hz)) (W.value hz) y) :
    wt (W.rows hz s b t) t F (cellPolicy a D d f c α r) K (W.partialData hz K)
      (CrossBudget.clip (perfect a) K (walks s b) y) = 1 :=
  Honest.certified_wt t F (cellPolicy a D d f c α r) (W.honest hz s) rfl hk
    (certified_clip t F (full_scale a) hk (full_cap a) (subset_univ K)
      (W.policy_restrict hz α r K) hy)

include F in
theorem clip_value (hk : K.card ≤ s) (y : Answers a U)
    (i : Fin (perfect a).size) (hi : i ∈ (perfect a).kept K) :
    proxy (perfect a) (cellPolicy a D d f c α r K (W.partialData hz K)) t
      (perfect a).size (CrossBudget.clip (perfect a) K (walks s b) y) i =
    proxy (perfect a) (cellPolicy a D d f c α r univ (W.full hz)) t (perfect a).size y i :=
  proxy_clip t F (full_scale a) hk (full_cap a) (subset_univ K)
    (W.policy_restrict hz α r K) y i hi

/-- The complete transcript can use an entirely different walk budget.
Only the combined request has to fit the smaller table. -/
theorem search_mean_of (hk : (H ∪ K).card ≤ s) {y : Answers a U}
    (hy : CrossBudget.Certified t (full_scale a) (full_cap a)
      (cellPolicy a D d f c α r univ (W.full hz)) (W.value hz) y)
    (test : (Fin (perfect a).size → ℝ) → ℝ)
    (ht : ∀ x₁ x₂, (∀ i ∈ K, x₁ i = x₂ i) → test x₁ = test x₂) :
    (Indexed.searchRead (profile a D d f c) (admitPaths a D d f c) t F α r E).mean
      (Indexed.compress (W.rows hz s b t)) K test =
    W.earlyWeight hz E y *
      test (proxy (perfect a) (cellPolicy a D d f c α r univ (W.full hz)) t (perfect a).size y) := by
  refine (Indexed.mean_single t F (cellPolicy a D d f c α r)
    ((profile a D d f c).forget (admitPaths a D d f c)) (W.rows hz s b t)
    E hk (W.rows_total hz s b t hk) (W.clip_wt hz t F α r hk hy) test).trans ?_
  apply congrArg₂ (· * ·)
  · exact E.visible (W.partialData hz H) _ _ (clip_visible (x := perfect a)
      (H := H) (K := H ∪ K) (s := s) (b := b) subset_union_left y)
  exact ht _ _ fun i hi => W.clip_value hz t F α r hk y i
    ((perfect a).subset_kept _ (mem_union_right _ hi))

variable {I : Type} [Fintype I] (β u : I → ℝ)

/-- The value used for the sparse experiment is the same decoded
position used in the full physical error estimate. -/
theorem search_mean (hh : H.card ≤ s) (hk : K.card ≤ s - H.card)
    (test : (Fin (perfect a).size → ℝ) → ℝ)
    (ht : ∀ x₁ x₂, (∀ i ∈ K, x₁ i = x₂ i) → test x₁ = test x₂) :
    (Indexed.searchRead (profile a D d f c) (admitPaths a D d f c) t F
      ((profile a D d f c).charges β u) (fun _ => u) E).mean
      (Indexed.compress (W.rows hz s b t)) K test =
    W.earlyWeight hz E (W.reply hz β u t) *
      test (W.decoded hz β u t (W.reply hz β u t)) :=
  W.search_mean_of hz t F E ((profile a D d f c).charges β u) (fun _ => u)
    (Observation.room hh hk) (y := W.reply hz β u t) (W.reply_at hz β u t) test ht

theorem search_deterministic (hh : H.card ≤ s) :
    (Indexed.searchRead (profile a D d f c) (admitPaths a D d f c) t F
      ((profile a D d f c).charges β u) (fun _ => u) E).Deterministic
      (Indexed.compress (W.rows hz s b t)) (W.earlyWeight hz E (W.reply hz β u t))
      (W.decoded hz β u t (W.reply hz β u t)) :=
  fun _ hk => W.search_mean hz t F E β u hh hk

/-- In the joint physical table the raw coordinates are the merged
positions and the proxy coordinates are the decoded full search. -/
theorem local_deterministic (h : ℕ) (hh : H.card ≤ s) :
    (Indexed.localRead (profile a D d f c) (admitPaths a D d f c) t F
      ((profile a D d f c).charges β u) (fun _ => u) E h).Deterministic
      (W.jointEntry hz s b h t) (W.earlyWeight hz E (W.reply hz β u t))
      (Sum.elim W.positions (W.decoded hz β u t (W.reply hz β u t))) := by
  have hr := Experiment.Deterministic.raw_truth (perfect a).leftOf
    (Indexed.rawRead (x := perfect a) (profile a D d f c)) h (W.rawAnswer hz)
  have he : (fun i => Indexed.rawRead (x := perfect a) (profile a D d f c)
      i (W.rawAnswer hz i)) = W.positions := funext (W.read_value hz)
  rw [he] at hr
  have hp := hr.parallel (W.search_deterministic hz t F E β u hh)
  rw [one_mul] at hp
  exact hp

end
end IntervalSums.Anchor.Subdivision.Witness
