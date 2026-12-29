/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierCheck

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replaying a verified subdivision on different coordinates

Membership of every coordinate in its recorded coarse leaf fixes all
midpoint decisions, including ties. Thus the original coarse shapes and
leaf names are admissible on the new coordinates. The final refinements
are computed afresh.
-/
namespace IntervalSums.Anchor.Subdivision
open Classical Finset Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {z w : ℕ → ℝ} {a D d f n j : ℕ} {g : ℝ} {c : Cell} {l r : Shape}
    {s : Finset ℕ} {b : ℕ → Cell}

private theorem found (c : Cell) (v u : ℝ) (x : Shape)
    (h : (follow c (locate v c x)).Contains u) :
    locate u c x = locate v c x := by
  induction x generalizing c with
  | leaf => rfl
  | fork l r hl hr =>
    rw [locate] at h
    rw [locate,locate]
    by_cases ha : v < (right c).lo
    · rw [if_pos ha,follow] at h
      have hb : u < (right c).lo := h.2.trans_le (inside (left c) _).2
      rw [if_pos ha,if_pos hb,hl _ h]
    rw [if_neg ha,follow] at h
    have hb : ¬u < (right c).lo := not_lt.mpr ((inside (right c) _).1.trans h.1)
    rw [if_neg ha,if_neg hb,hr _ h]

private theorem split_match
    (he : ∀ i ∈ s, locate (w i) c (.fork l r) = locate (z i) c (.fork l r)) :
    Lset s w c = Lset s z c ∧ Rset s w c = Rset s z c ∧
    (∀ i ∈ Lset s z c, locate (w i) (left c) l = locate (z i) (left c) l) ∧
    (∀ i ∈ Rset s z c, locate (w i) (right c) r = locate (z i) (right c) r) := by
  have ht (i) (hi : i ∈ s) : takeLeft w c i ↔ takeLeft z c i := by
    have h := he i hi
    unfold takeLeft
    rw [locate,locate] at h
    split at h <;> split at h <;> simp_all only [List.cons.injEq, Bool.false_eq_true,
      Bool.true_eq_false,false_and]
  refine ⟨filter_congr ht,filter_congr (fun i hi => not_congr (ht i hi)),?_,?_⟩
  · intro i hi
    obtain ⟨hm,hz⟩ := mem_filter.mp hi
    have h := he i hm
    have hw := (ht i hm).mpr hz
    unfold takeLeft at hw hz
    simpa only [locate,if_pos hw,if_pos hz,List.cons.injEq,true_and] using h
  · intro i hi
    obtain ⟨hm,hz⟩ := mem_filter.mp hi
    have h := he i hm
    have hw := mt (ht i hm).mp hz
    unfold takeLeft at hw hz
    simpa only [locate,if_neg hw,if_neg hz,List.cons.injEq,true_and] using h

theorem Builds.replay (h : Builds z D a d g j f s c l b)
    (he : ∀ i ∈ s, locate (w i) c l = locate (z i) c l) :
    ∃ b', Builds w D a d g j f s c l b' := by
  induction h with
  | leaf ht => exact ⟨_,.leaf ht⟩
  | fork ht _ _ hl hr =>
    obtain ⟨ha,hb,h₁,h₂⟩ := split_match he
    obtain ⟨a',ha'⟩ := hl h₁
    obtain ⟨b',hb'⟩ := hr h₂
    exact ⟨_,.fork ht (ha.symm ▸ ha') (hb.symm ▸ hb')⟩

namespace Witness

variable (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) (hw : Monotone w)

private theorem same_label (p q : ℕ → List Bool)
    (hp : Consecutive n p) (hq : Consecutive n q)
    (hd : ∀ i < n, (p i).length ≤ f+1) (he : ∀ i < n, (q i).length ≤ f+1)
    (heq : ∀ i < n, p i = q i) (i : ℕ) (hi : i < n) :
    LeafName.label n D f p hp hd i hi = LeafName.label n D f q hq he i hi := by
  have hs : block n p i = block n q i :=
    filter_congr (fun j hj => by rw [heq j (mem_range.mp hj),heq i hi])
  have hf : firstIn n p i = firstIn n q i := by simp only [firstIn,hs]
  have ha : LeafName.fineAt n D f p i ↔ LeafName.fineAt n D f q i := by
    simp only [LeafName.fineAt,heq i hi,hs]
  apply LeafName.ext
  · rw [LeafName.path_label,LeafName.path_label,heq i hi]
  all_goals
    by_cases h : LeafName.fineAt n D f p i
    · simp only [LeafName.label,dif_pos h,dif_pos (ha.mp h),hf,hs]
    · simp only [LeafName.label,dif_neg h,dif_neg (mt ha.mpr h)]

theorem replay (h : ∀ i, (follow c (W.leaf hz i).path).Contains (w ((perfect a).orderAt 0 i))) :
    ∃ V : Witness w D a d f (perfect a).size g c, V.full hw = W.full hz := by
  have hc (j) (hj : j < (perfect a).size) : (follow c (W.path j)).Contains (w j) := by
    obtain ⟨i,hi⟩ := (rankEquiv (perfect a)).surjective ⟨j,hj⟩
    have hi' : (perfect a).orderAt 0 i = j := congrArg Fin.val hi
    have hh := h i
    rw [W.leaf_path hz i,hi'] at hh
    exact hh
  have he (j) (hj : j < (perfect a).size) :
      locate (w j) c (.fork W.l W.r) = W.path j :=
    found c (z j) (w j) (.fork W.l W.r) (hc j hj)
  obtain ⟨ha,hb,hl,hr⟩ := split_match (s:=range (perfect a).size)
    (l:=W.l) (r:=W.r) (z:=z) (w:=w) (c:=c) (fun i hi => he i (mem_range.mp hi))
  obtain ⟨b',hl'⟩ := W.hl.replay hl
  obtain ⟨e',hr'⟩ := W.hr.replay hr
  have hu (j) (hj : j < (perfect a).size) : c.Contains (w j) :=
    ⟨(Subdivision.inside c (W.path j)).1.trans (hc j hj).1,(hc j hj).2.trans_le (Subdivision.inside c (W.path j)).2⟩
  let V : Witness w D a d f (perfect a).size g c :=
    ⟨W.l,W.r,b',e',ha.symm ▸ hl',hb.symm ▸ hr',hu,W.width,W.scale⟩
  refine ⟨V,Subtype.ext (funext fun i => ?_)⟩
  exact same_label V.path W.path (V.consecutive hw) (W.consecutive hz) V.depth W.depth
    he (rankEquiv (perfect a) i.val) (rankEquiv (perfect a) i.val).isLt

end Witness
end

namespace Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Adaptive Comparison.Batch Flow.Transcript
noncomputable section

variable {z w : ℕ → ℝ} {a D d f U s b : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) (hw : Monotone w)
    {I : Type} [Fintype I] (α r : I → ℝ) (t : Seed U hU)
    (F : Scale (perfect a) (perfect a).size a b s)
    {K : Finset (Fin (perfect a).size)} (hk : K.card ≤ s)

/-- A full verified trace is the honest trace of an actual subdivision
of the verified coordinates, with identical descriptor and answers. -/
theorem replay_checked (hf : K = univ)
    (h : ∀ i, EdgeTrace.checked t (W.edgeTrace hz α r t F hk) i (w ((perfect a).orderAt 0 i))) :
    ∃ V : Witness w D a d f (perfect a).size g c, V.full hw = W.full hz ∧
      V.reply hw α r t = W.reply hz α r t ∧
      V.decoded hw α r t (V.reply hw α r t) = W.decoded hz α r t (W.reply hz α r t) := by
  subst K
  have he (i) : W.retained hz univ i = W.leaf hz i :=
    W.retained_eq hz ((perfect a).subset_kept univ (mem_univ i))
  have hc (i) : (follow c (W.leaf hz i).path).Contains (w ((perfect a).orderAt 0 i)) := by
    rw [← he i]
    exact (h i).1
  obtain ⟨V,hV⟩ := W.replay hz hw hc
  let y := W.reply hz α r t
  have hp : V.padded hw α r t y = W.padded hz α r t y := by rw [padded,padded,hV]
  have hl (i) : V.leaf hw i = W.retained hz univ i := by
    rw [he i,← V.name_full hw,← W.name_full hz,hV]
  have hy : V.reply hw α r t = y := by
    apply Eq.symm
    apply (V.reply_iff hw α r t y).mpr
    rw [V.checks_iff hw α r t y,hp]
    refine ⟨((W.checks_iff hz α r t y).mp ((W.reply_iff hz α r t y).mp rfl)).1,?_⟩
    rintro ⟨⟨i,j⟩,l⟩ p v hv
    change v = truthful t ((V.leaf hw i).readRaw c d (w ((perfect a).orderAt 0 i))) p
    rw [hl]
    refine (h i).2 j.val l p v ?_
    rw [W.trace_stable hz α r t F hk]
    have hi := (perfect a).subset_kept univ (mem_univ i)
    simp only [Stable.restrict,Stable.mask,if_pos hi]
    exact (Stable.extend_address (Padding.strip (W.padded hz α r t y)) ((i,j),l)).trans hv
  refine ⟨V,hV,hy,?_⟩
  rw [hy,decoded,decoded,hV]

end
end Witness
end IntervalSums.Anchor.Subdivision
