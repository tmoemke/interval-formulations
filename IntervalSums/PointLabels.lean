/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deterministic experiments and signed label tests

If every admissible local mean is evaluation at a fixed vector times
a common mass, then the joint labels have a point law of that mass.
At positive mass the answer is the last successful threshold in each
slot. At zero mass the same formula works even for an unordered vector.
-/
namespace IntervalSums.Labels.Multi
open Finset Flow Classical
noncomputable section

variable {P I C : Type} {q : I → ℕ} {ord : P → P → Prop}

namespace Thresholds
variable (T : Thresholds ord q) (x : P → ℝ)

def Matches (y : Label q) : Prop :=
  ∀ i j, T.value i j x = if j.val ≤ (y i).val then 1 else 0

def hits (i : I) := univ.filter (fun j => T.value i j x = 1)

theorem hits_nonempty (i : I) : (T.hits x i).Nonempty :=
  ⟨0,by simp [hits,value]⟩

theorem last_hit_lt (i : I) : ((T.hits x i).max' (T.hits_nonempty x i)).val < q i := by
  let j := (T.hits x i).max' (T.hits_nonempty x i)
  have he : T.value i j x = 1 := (mem_filter.mp (max'_mem (T.hits x i) (T.hits_nonempty x i))).2
  change j.val < q i
  by_contra hn
  have hj : j.val = q i := by omega
  simp [value,hj,(T.positive i).ne',read] at he

def labelOf : Label q := fun i =>
  ⟨((T.hits x i).max' (T.hits_nonempty x i)).val,T.last_hit_lt x i⟩

theorem matches_of_antitone (h : ∀ i, Antitone fun j => T.value i j x) :
    T.Matches x (T.labelOf x) := by
  intro i j
  have hb : T.value i j x = 0 ∨ T.value i j x = 1 := by
    unfold value
    split
    · exact Or.inr rfl
    cases T.read i j with
    | none => exact Or.inl rfl
    | some p => simp; exact lt_or_ge _ _
  split
  · rename_i hj
    have hm : T.value i ((T.hits x i).max' (T.hits_nonempty x i)) x = 1 :=
      (mem_filter.mp (max'_mem (T.hits x i) (T.hits_nonempty x i))).2
    have he := h i (show j ≤ (T.hits x i).max' (T.hits_nonempty x i) from hj)
    dsimp only at he
    rw [hm] at he
    exact hb.resolve_left fun hz => by rw [hz] at he; exact not_le.mpr zero_lt_one he
  · rename_i hj
    exact hb.resolve_right fun he => hj
      (le_max' (T.hits x i) j (mem_filter.mpr ⟨mem_univ _,he⟩))

variable {T x} {y : Label q}

theorem Matches.eq_labelOf (h : T.Matches x y) : y = T.labelOf x := by
  funext i
  apply Fin.ext
  apply le_antisymm
  · exact le_max' (T.hits x i) (y i).castSucc
      (mem_filter.mpr ⟨mem_univ _,by rw [h]; simp⟩)
  · let j := (T.hits x i).max' (T.hits_nonempty x i)
    have hm : T.value i j x = 1 := (mem_filter.mp (max'_mem (T.hits x i) (T.hits_nonempty x i))).2
    rw [h] at hm
    exact of_not_not fun he => zero_ne_one ((if_neg he).symm.trans hm)

theorem Matches.interior (h : T.Matches x y) (i : I) {j : ℕ} (hj : 0 < j) (hu : j < q i) :
    j ≤ (y i).val ↔ x (T.key i j hj hu) ≤ T.cut i := by
  have he := h i ⟨j,Nat.lt_succ_of_lt hu⟩
  simp only [value,read,if_neg hj.ne',dif_pos (And.intro hj hu)] at he
  split_ifs at he <;> first | norm_num at he; done | tauto

/-- It suffices to check only interior ranks. The two endpoints are
forced by the label type and the definition of the tests. -/
theorem matches_iff : T.Matches x y ↔
    ∀ i j (hj : 0 < j) (hu : j < q i), j ≤ (y i).val ↔ x (T.key i j hj hu) ≤ T.cut i := by
  refine ⟨fun h i _ hj hu => h.interior i hj hu,?_⟩
  intro h i j
  by_cases h0 : j.val = 0
  · simp [value,h0]
  have hj := Nat.pos_of_ne_zero h0
  by_cases hu : j.val < q i
  · simp [value,read,h0,hj,hu,h i j.val hj hu]
  have hn : ¬ j.val ≤ (y i).val := not_le.mpr ((y i).isLt.trans_le (le_of_not_gt hu))
  simp [value,read,h0,hu,hn]

end Thresholds

namespace Experiment
variable {R : Experiment P C} {v : C → ℝ} {x : P → ℝ} {t : ℝ}

/-- The fixed vector need only be read on the requested coordinates. -/
def Deterministic (R : Experiment P C) (v : C → ℝ) (t : ℝ) (x : P → ℝ) : Prop :=
  ∀ K, R.allows K → ∀ f : (P → ℝ) → ℝ,
    (∀ y z, (∀ p ∈ K, y p = z p) → f y = f z) → R.mean v K f = t * f x

def point (ht : 0 ≤ t) (y : Label q) : Law (Label q) :=
  ⟨Unit,inferInstance,fun _ => t,fun _ => ht,fun _ => y⟩

@[simp] theorem point_avg (ht : 0 ≤ t) (y : Label q) (f : Label q → ℝ) :
    (point ht y).avg f = t * f y := by simp [Law.avg,point]

theorem point_support (ht : 0 ≤ t) (y : Label q) : (point ht y).Supports (· = y) :=
  fun _ _ => rfl

namespace Deterministic

theorem raw_truth {A : Type} [Fintype A] (ord : P → P → Prop)
    (read : P → A → ℝ) (b : ℕ) (u : P → A) :
    (raw ord (Panel.allows b) read (Panel.encode b)).Deterministic
      (Panel.truth b u) 1 (fun p => read p (u p)) := by
  intro K hk f hf
  rw [one_mul]
  exact Panel.truth_mean u hk f hf

theorem scale (h : R.Deterministic v t x) (a : ℝ) :
    R.Deterministic (fun c => a * v c) (a*t) x := by
  intro K hk f hf
  rw [mul_assoc,← h K hk _ hf]
  simp only [mean,mul_sum,mul_assoc]

/-- Independent truthful sections compose at the same fixed vectors. -/
theorem parallel {Q D : Type} {S : Experiment Q D} {w : D → ℝ} {y : Q → ℝ} {u : ℝ}
    (h : R.Deterministic v t x) (k : S.Deterministic w u y) :
    (R.parallel S).Deterministic (fun p => v p.1 * w p.2) (t*u) (Sum.elim x y) := by
  intro K hk f hf
  have he (z : Q → ℝ) : R.mean v K.toLeft (fun a => f (Sum.elim a z)) =
      t * f (Sum.elim x z) := by
    apply h _ hk.1
    intro a b hab
    apply hf
    rintro (p|p) hp
    · exact hab p (mem_toLeft.mpr hp)
    rfl
  have hu : S.mean w K.toRight (fun z => f (Sum.elim x z)) = u * f (Sum.elim x y) := by
    apply k _ hk.2
    intro a b hab
    apply hf
    rintro (p|p) hp
    · rfl
    exact hab p (mem_toRight.mpr hp)
  rw [read_both,mul_assoc,← hu]
  simp only [both,mean,mul_sum,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  have hz := congrArg (fun r => w (S.code K.toRight z) * r * S.factor K.toRight z)
    (he (S.value K.toRight z))
  simp only [mean,mul_sum,sum_mul] at hz
  refine Eq.trans ?_ (hz.trans ?_)
  · exact sum_congr rfl fun i _ => by ring
  ring

variable [Fintype I] (h : R.Deterministic v t x) (g : R.Good v)
    (T : Thresholds R.ord q) (fit : Fits T R.allows)

include h g fit

theorem nonneg : 0 ≤ t := by
  let K := T.tests.keys (fun _ => 0)
  have he := h K (allowed_keys T fit _) (fun _ => 1) (fun _ _ _ => rfl)
  rw [mul_one] at he
  rw [← he]
  exact ((R.family v g).μ K).avg_nonneg (f := fun _ => 1) fun _ _ => zero_le_one

/-- Only the two neighboring tests are needed for monotonicity at each rank. -/
theorem antitone (ht : 0 < t) (i : I) : Antitone fun j => T.value i j x := by
  apply Fin.antitone_iff_succ_le.mpr
  intro j
  let y : Label q := fun l => ⟨min j.val (q l - 1),by have := T.positive l; omega⟩
  have hy : y i = j := Fin.ext (min_eq_left (by omega))
  let K := T.tests.neighbors y
  have hk : R.allows K := fit y _ (Subset.refl _)
  have ha : T.tests.stored K i j.castSucc := by
    intro p hp
    exact mem_union_left _ (T.tests.mem_keys.mpr ⟨i,by simpa only [hy] using hp⟩)
  have hb : T.tests.stored K i j.succ := by
    intro p hp
    exact mem_union_right _ (T.tests.mem_keys.mpr ⟨i,by simpa only [hy] using hp⟩)
  let L := (R.family v g).μ K
  have he (a) (ha : T.tests.stored K i a) :
      L.avg (T.value i a) = t * T.value i a x :=
    h K hk _ fun u v hu => T.tests.depends i a u v fun p hp => hu p (ha p hp)
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← he _ ha,← he _ hb]
  exact L.avg_mono fun j' hj => T.next i j _ ha hb (g.ordered K hk j' hj)

theorem label_matches (ht : 0 < t) : T.Matches x (T.labelOf x) :=
  T.matches_of_antitone x (h.antitone g T fit ht)

theorem unique_label (ht : 0 < t) : ∃! y, T.Matches x y :=
  ⟨T.labelOf x,h.label_matches g T fit ht,fun _ hy => hy.eq_labelOf⟩

theorem realizes_of_matches (ht : 0 ≤ t) {y : Label q}
    (hy : 0 < t → T.Matches x y) : R.Realizes v T (point ht y) := by
  let M := R.family v g
  have hm : moments (point ht y) = momentAt T M := by
    funext a
    change (point ht y).avg (tail a) =
      R.mean v (T.tests.keys a) (fun z => ∏ i, T.tests.value i (a i) z)
    rw [point_avg,h _ (allowed_keys T fit a) _ (depends T a)]
    rcases ht.eq_or_lt with he|hp
    · simp [← he]
    exact congrArg (t * ·) (prod_congr rfl fun i _ => (hy hp i (a i)).symm)
  refine ⟨congrFun hm,?_,fun hij he => Multi.mean_mismatch T M fit hm hij he⟩
  rw [point_avg,h ∅ (fit y _ (empty_subset _)) _ (fun _ _ _ => rfl)]

theorem realizes (ht : 0 ≤ t) : R.Realizes v T (point ht (T.labelOf x)) :=
  h.realizes_of_matches g T fit ht (h.label_matches g T fit)

theorem avg {W : Law (Label q)} (hw : R.Realizes v T W) (f : Label q → ℝ) :
    W.avg f = t * f (T.labelOf x) := by
  have ht := h.nonneg g T fit
  have hv := h.realizes g T fit ht
  exact (Labels.unique (funext fun a => (hw.tails a).trans (hv.tails a).symm) f).trans
    (point_avg _ _ _)

theorem supports {W : Law (Label q)} (hw : R.Realizes v T W) :
    W.Supports (· = T.labelOf x) := by
  intro j hj
  by_contra he
  let f (z : Label q) : ℝ := if z = T.labelOf x then 0 else 1
  have hz : W.avg f = 0 := by rw [h.avg g T fit hw]; simp [f]
  have hp : 0 < W.avg f := by
    refine sum_pos' (fun i _ => mul_nonneg (W.nonneg i) ?_) ⟨j,mem_univ _,?_⟩
    · exact ite_nonneg le_rfl zero_le_one
    · simpa only [f,if_neg he,mul_one] using hj
  exact hp.ne' hz

end Deterministic
end Experiment
end
end IntervalSums.Labels.Multi

namespace IntervalSums.Signed
open Flow Labels Labels.Multi Labels.Multi.Joint
noncomputable section

variable {Ω C P I : Type} [Fintype Ω] (p : Ω → ℝ) {V : Space C} {R : Experiment P C}
    (M : Ω → C → ℝ) [Fintype I] {q : I → ℕ} (T : Thresholds R.ord q)
    {t : Ω → ℝ} {x : Ω → P → ℝ}

/-- A prescribed truthful label only needs to match for positive
mass. Its value at a zero-mass observation is irrelevant. -/
theorem point_labels_given (hp : Positive p M) (h : ∀ ω, Feasible V (M ω))
    (r : Reads V R) (fit : Fits T R.allows)
    (hd : ∀ ω, R.Deterministic (M ω) (t ω) (x ω))
    (y : Ω → Label q) (hy : ∀ ω, 0 < t ω → T.Matches (x ω) (y ω)) :
    ∃ B, R.Realizes (table p M) T B ∧
      ∀ f, B.avg f = eval p (fun ω => t ω * f (y ω)) := by
  have ht (ω) := (hd ω).nonneg (r _ (h ω)) T fit
  let L (ω) := Experiment.point (ht ω) (y ω)
  have hl (ω) : R.Realizes (M ω) T (L ω) :=
    (hd ω).realizes_of_matches (r _ (h ω)) T fit (ht ω) (hy ω)
  simpa only [L,Experiment.point_avg] using labels p M T L hp h r fit hl

/-- After a signed combination, a single nonnegative law gives the
signed sum of point evaluations for every function of the labels. -/
theorem point_labels (hp : Positive p M) (h : ∀ ω, Feasible V (M ω))
    (r : Reads V R) (fit : Fits T R.allows)
    (hd : ∀ ω, R.Deterministic (M ω) (t ω) (x ω)) :
    ∃ B, R.Realizes (table p M) T B ∧
      ∀ f, B.avg f = eval p (fun ω => t ω * f (T.labelOf (x ω))) := by
  exact point_labels_given p M T hp h r fit hd _ fun ω =>
    (hd ω).label_matches (r _ (h ω)) T fit

theorem point_nonneg (hp : Positive p M) (h : ∀ ω, Feasible V (M ω))
    (r : Reads V R) (fit : Fits T R.allows)
    (hd : ∀ ω, R.Deterministic (M ω) (t ω) (x ω))
    (f : Label q → ℝ) (hf : ∀ y, 0 ≤ f y) :
    0 ≤ eval p (fun ω => t ω * f (T.labelOf (x ω))) := by
  obtain ⟨B,_,he⟩ := point_labels p M T hp h r fit hd
  rw [← he]
  exact B.avg_nonneg fun _ _ => hf _

end
end IntervalSums.Signed
