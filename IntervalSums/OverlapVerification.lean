/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridFitAllocation
public import IntervalSums.SparseVerifier

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single verification transcript at different capacities

A verification outcome consists of the retained names and a sparse record on
stable addresses. Its observation is an indicator on physical rows. The
restriction to a child keeps the actual probes, including the absent ones.
The named record also determines the proxy at every retained pivot.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Pivot.Band.CrossBudget Comparison.Adaptive Flow.Transcript
noncomputable section

set_option synthInstance.maxSize 2048

abbrev EdgeTrace (a D d f U s b : ℕ) (c : Cell) (K : Finset (Fin (perfect a).size)) :=
  (header a D d f c).Data a (x := perfect a) K × ↥(Stable.visible (perfect a) s b U K)

variable {z : ℕ → ℝ} {a D d f U s b s' b' : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)
    {I : Type} [Fintype I] (α r : I → ℝ) (t : Seed U hU)
    (F : Scale (perfect a) (perfect a).size a b s)
    (G : Scale (perfect a) (perfect a).size a b' s')
    {K J : Finset (Fin (perfect a).size)} (hk : K.card ≤ s) (hj : J.card ≤ s')

def encodeTrace (u : (header a D d f c).Data a (x := perfect a) K)
    (y : Replies (perfect a).size (walks s b) U) : EdgeTrace a D d f U s b c K :=
  (u,⟨_,stable_visible t F hk (policy α r a D d f c K u) y⟩)

def edgeTrace : EdgeTrace a D d f U s b c K :=
  encodeTrace α r t F hk (W.partialData hz K)
    (CrossBudget.clip (perfect a) K (walks s b) (W.reply hz α r t))

def traceObservation (v : EdgeTrace a D d f U s b c K) :
    Observation K s b U ((header a D d f c).Data a (x := perfect a)) where
  test u y := if encodeTrace α r t F hk u
    (CrossBudget.clip (perfect a) K (walks s b) y) = v then 1 else 0
  pos _ _ := ite_nonneg zero_le_one le_rfl
  visible u y w h := by
    have hc : CrossBudget.clip (perfect a) K (walks s b) w =
        CrossBudget.clip (perfect a) K (walks s b) y := by
      funext i
      by_cases hi : i.1.1 ∈ (perfect a).kept K
      · have he := mem_completions.mp h i (by simp [viewSlots,hi])
        simp [CrossBudget.clip,resize,hi,he]
      simp [CrossBudget.clip,hi]
    rw [hc]

theorem trace_weight (v : EdgeTrace a D d f U s b c K) :
    W.earlyWeight hz (traceObservation α r t F hk v) (W.reply hz α r t) =
      if W.edgeTrace hz α r t F hk = v then 1 else 0 := by
  let y := W.reply hz α r t
  have hc : CrossBudget.clip (perfect a) K (walks s b)
      (CrossBudget.clip (perfect a) K (walks s b) y) =
      CrossBudget.clip (perfect a) K (walks s b) y := by
    funext i
    by_cases hi : i.1.1 ∈ (perfect a).kept K <;> simp [CrossBudget.clip,resize,hi]
  dsimp only [y] at hc
  simp only [earlyWeight,traceObservation,edgeTrace,hc]

theorem trace_sum :
    ∑ v : EdgeTrace a D d f U s b c K,
      W.earlyWeight hz (traceObservation α r t F hk v) (W.reply hz α r t) = 1 := by
  simp [W.trace_weight hz α r t F hk]

theorem trace_stable :
    (W.edgeTrace hz α r t F hk).2.val =
      Stable.restrict K (W.sourceEntry hz α r t (W.reply hz α r t)) :=
  (restrict_entry t F (full_scale a) hk (full_cap a) (subset_univ K)
    (y := CrossBudget.clip (perfect a) K (walks s b) (W.reply hz α r t))
    (z := W.reply hz α r t)
    (clip_compatible (W.policy_restrict hz ((profile a D d f c).charges α r)
      (fun _ => r) K))).symm

/-- Only the request sets need to be nested. Neither walk budget needs
to be bounded by the other. -/
def EdgeTrace.Child (sub : K ⊆ J) (v : EdgeTrace a D d f U s' b' c J)
    (w : EdgeTrace a D d f U s b c K) : Prop :=
  (profile a D d f c).forget (admitPaths a D d f c) sub v.1 = w.1 ∧
  Stable.restrict K v.2.val = w.2.val

theorem EdgeTrace.child_unique {sub : K ⊆ J} {v : EdgeTrace a D d f U s' b' c J}
    {w w' : EdgeTrace a D d f U s b c K} (h : Child sub v w) (h' : Child sub v w') :
    w = w' :=
  Prod.ext (h.1.symm.trans h'.1) (Subtype.ext (h.2.symm.trans h'.2))

theorem trace_child (sub : K ⊆ J) :
    EdgeTrace.Child sub (W.edgeTrace hz α r t G hj) (W.edgeTrace hz α r t F hk) := by
  refine ⟨rfl,?_⟩
  rw [W.trace_stable hz α r t G hj,W.trace_stable hz α r t F hk,Stable.restrict_comp sub]

theorem trace_child_weight (sub : K ⊆ J) (v : EdgeTrace a D d f U s' b' c J)
    (w : EdgeTrace a D d f U s b c K)
    (hv : W.earlyWeight hz (traceObservation α r t G hj v) (W.reply hz α r t) ≠ 0) :
    W.earlyWeight hz (traceObservation α r t F hk w) (W.reply hz α r t) =
      if EdgeTrace.Child sub v w then 1 else 0 := by
  rw [W.trace_weight hz α r t G hj v] at hv
  rw [W.trace_weight hz α r t F hk w]
  have he : W.edgeTrace hz α r t G hj = v := by
    by_contra hn
    exact hv (if_neg hn)
  have hc := W.trace_child hz α r t F G hk hj sub
  rw [he] at hc
  have iff : W.edgeTrace hz α r t F hk = w ↔ EdgeTrace.Child sub v w :=
    ⟨fun h => h ▸ hc, fun h => EdgeTrace.child_unique hc h⟩
  simp only [iff]

def EdgeTrace.answers (v : EdgeTrace a D d f U s b c K) :
    Replies (perfect a).size (walks s b) U :=
  fun i => (v.2.val (Stable.address i)).elim 0 Prod.snd

def EdgeTrace.proxyAt (v : EdgeTrace a D d f U s b c K) :=
  proxy (perfect a) (policy α r a D d f c K v.1) t (perfect a).size v.answers

theorem trace_answers :
    (W.edgeTrace hz α r t F hk).answers =
      CrossBudget.clip (perfect a) K (walks s b) (W.reply hz α r t) := by
  let y := CrossBudget.clip (perfect a) K (walks s b) (W.reply hz α r t)
  let p := policy α r a D d f c K (W.partialData hz K)
  have hy : CrossBudget.Certified t F hk p (W.value hz) y :=
    certified_clip t F (full_scale a) hk (full_cap a) (subset_univ K)
      (W.policy_restrict hz ((profile a D d f c).charges α r) (fun _ => r) K)
      ((W.reply_iff hz α r t _).mp rfl)
  funext i
  change ((stableRecord t F hk p y) (Stable.address i)).elim 0 Prod.snd = y i
  rw [stableRecord,Stable.extend_address]
  cases h : readout t F p K hk y i with
  | none =>
    have he := hy i
    rw [h] at he
    simp [Padding.strip,record,h,he]
  | some q => simp [Padding.strip,record,h]

theorem trace_proxy (i : Fin (perfect a).size) (hi : i ∈ (perfect a).kept K) :
    (W.edgeTrace hz α r t F hk).proxyAt α r t i =
      W.decoded hz α r t (W.reply hz α r t) i := by
  rw [EdgeTrace.proxyAt,W.trace_answers hz α r t F hk]
  exact W.clip_value hz t F ((profile a D d f c).charges α r) (fun _ => r) hk _ i hi

/-- At every retained mark the physical check can use the name from
the child record and the one local coordinate alone. -/
theorem trace_truthful (i : Fin (perfect a).size) (hi : i ∈ (perfect a).kept K)
    (j : ℕ) (u : Slot (steps U)) (q : Probe (steps U)) (v : Reply)
    (he : (W.edgeTrace hz α r t F hk).2.val ((i,j),u) = some (q,v)) :
    v = truthful t (((profile a D d f c).name (admitPaths a D d f c) K
      (W.edgeTrace hz α r t F hk).1 i).readRaw c d (z ((perfect a).orderAt 0 i))) q := by
  rw [W.trace_stable hz α r t F hk,Stable.restrict,Stable.mask,if_pos hi] at he
  change v = truthful t ((W.retained hz K i).readRaw c d (z ((perfect a).orderAt 0 i))) q
  rw [W.read_raw hz hi]
  have hc := ((W.checks_iff hz α r t _).mp ((W.reply_iff hz α r t _).mp rfl)).2
  by_cases h : j < walks (2^a) 0
  · rw [sourceEntry,Stable.extend,dif_pos h] at he
    exact hc ((i,⟨j,h⟩),u) q v he
  rw [sourceEntry,Stable.extend,dif_neg h] at he
  contradiction

end
end IntervalSums.Anchor.Subdivision.Witness
