/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandRestriction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Search agreement across different walk budgets

Both searches use the same tree and the same top interval. Each
budget separately bounds the cost of a shared pivot for *any*
feedback, even when that feedback has a different number of slots.
Thus the common prefix suffices to determine every inherited range,
and the additional walk names are inactive at shared pivots.
-/
namespace IntervalSums.Anchor.Search.Requests

/-- In contrast to full equality of ancestor callbacks, agreement up
to the realized cost of each ancestor suffices. -/
theorem window_prefix (x : Requests) {f g : Feedback} (o l h i : ℕ)
    (he : ∀ j, x.ancestor o i j → ∀ r < cost (x.window f o l h j), f j r = g j r) :
    x.window f o l h i = x.window g o l h i := by
  induction x generalizing o l h with
  | empty => rfl
  | pivot t a b ha hb =>
    by_cases hi : o < i
    · have h₀ : ∀ r < cost (l,h), f o r = g o r := by
        simpa only [window,if_neg (lt_irrefl o)] using he o ⟨hi,Or.inl rfl⟩
      have hp : result (f o) l h = result (g o) l h :=
        congrArg Prod.fst (seek_past l h _ h₀)
      simp only [window,if_pos hi,← hp]
      split
      · rename_i hleft
        apply ha
        intro j hj
        have h₁ : o < j := a.ancestor_ge hj
        have h₂ := (a.ancestor_lt hj).trans hleft
        simpa only [window,if_pos h₁,if_pos h₂] using
          he j ⟨hi,Or.inr (by rwa [if_pos hleft])⟩
      · rename_i hright
        apply hb
        intro j hj
        have h₂ := b.ancestor_ge hj
        have h₁ : o < j := by omega
        simpa only [window,if_pos h₁,if_neg (not_lt.mpr h₂)] using
          he j ⟨hi,Or.inr (by rwa [if_neg hright])⟩
    simp only [window,if_neg hi]

end IntervalSums.Anchor.Search.Requests

namespace IntervalSums.Comparison.Pivot.Band.CrossBudget
open Finset Batch Anchor.Search Requests Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s a' b' s' R R' : ℕ} {hU : 0 < U} {x : Requests}
    {K J : Finset (Fin x.size)} {i : Fin x.size} {p q : Fin x.size → Rule d}

/-- Equal numerical walk indices name the same comparison, even though
their types can have different upper bounds. -/
structure Compatible (x : Requests) (K J : Finset (Fin x.size))
    (p q : Fin x.size → Rule d) (y : Replies x.size R U) (z : Replies x.size R' U) : Prop where
  rule : ∀ i ∈ x.kept K, i ∈ x.kept J → p i = q i
  reply : ∀ i ∈ x.kept K, i ∈ x.kept J → ∀ r : Fin R, ∀ v : Fin R', r.val = v.val →
    ∀ u, y ((i,r),u) = z ((i,v),u)

theorem length_le (F : Scale x m a b s) (hk : K.card ≤ s)
    (f : Answers x.size R) (hi : i ∈ x.kept K) : x.lengths 0 m f i ≤ walks s b := by
  have hu := x.selected_bound K f F.height (Nat.zero_le m)
    (by simpa using F.span) hk F.pos F.enough
  have hs := (single_le_sum (f := x.selected 0 m K f)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hu
  simpa only [selected,if_pos hi] using hs

variable (t : Seed U hU) (F : Scale x m a b s) (G : Scale x m a' b' s')
    (hk : K.card ≤ s) (hj : J.card ≤ s')
    {y : Replies x.size (walks s b) U} {z : Replies x.size (walks s' b') U}

include F G hk hj in
theorem common_bound (f : Answers x.size R) (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J) :
    x.lengths 0 m f i ≤ min (walks s b) (walks s' b') :=
  le_min (length_le F hk f hi) (length_le G hj f hi')

include G hj in
theorem inactive (p : Fin x.size → Rule d) (y : Replies x.size (walks s b) U)
    (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J) (r : Fin (walks s b))
    (hr : min (walks s b) (walks s' b') ≤ r.val) :
    (i,r) ∉ Budget.active (walks s b) ((search p t F K hk).lengths y) := by
  have h := (common_bound F G hk hj (feed x p t y) hi hi').trans hr
  simp only [Budget.active,mem_filter,mem_univ,true_and,search,selected,if_pos hi]
  exact not_lt.mpr h

include G hj in
theorem extra (p : Fin x.size → Rule d) (y : Replies x.size (walks s b) U)
    (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J) (r : Fin (walks s b))
    (hr : walks s' b' ≤ r.val) (u : Slot (steps U)) :
    readout t F p K hk y ((i,r),u) = none := by
  exact if_neg (inactive t F G hk hj p y hi hi' r ((min_le_right _ _).trans hr))

variable (h : Compatible x K J p q y z)

include h in
private theorem feedback_eq (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J) (r : ℕ)
    (hr : r < min (walks s b) (walks s' b')) :
    extend (feed x p t y) i r = extend (feed x q t z) i r := by
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hr
  have he := h.reply i hi hi' ⟨r,hu⟩ ⟨r,hv⟩ rfl
  funext j
  simp only [Requests.extend,dif_pos i.isLt,dif_pos hu,dif_pos hv,feed,h.rule i hi hi',he]

include F G hk hj h

theorem span (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J) :
    x.spanAt 0 m (feed x p t y) i = x.spanAt 0 m (feed x q t z) i := by
  apply window_prefix
  intro j hj' r hr
  let l : Fin x.size := ⟨j,(x.ancestor_lt hj').trans i.isLt⟩
  have h₁ := x.kept_closed K i hi l hj'
  have h₂ := x.kept_closed J i hi' l hj'
  exact feedback_eq t h h₁ h₂ r
    (hr.trans_le (common_bound F G hk hj (feed x p t y) h₁ h₂))

theorem same (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J) :
    proxy x p t m y i = proxy x q t m z i := by
  have hw := span t F G hk hj h hi hi'
  have he := feedback_eq t h hi hi'
  have hb := common_bound F G hk hj (feed x p t y) hi hi'
  unfold proxy guess result
  dsimp only
  rw [h.rule i hi hi',← hw]
  exact congrArg (fun w : ℕ × ℕ => (q i).decode w.1)
    (seek_past _ _ _ (fun j hj => he j (hj.trans_le hb)))

theorem shared (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J)
    (r : Fin (walks s b)) (v : Fin (walks s' b')) (hr : r.val = v.val) :
    x.selected 0 m K (feed x p t y) i = x.selected 0 m J (feed x q t z) i ∧
    x.midpoint 0 m (feed x p t y) (i,r) = x.midpoint 0 m (feed x q t z) (i,v) := by
  have hw := span t F G hk hj h hi hi'
  have he (j) (hj : j < r.val) := feedback_eq t h hi hi' j
    (hj.trans (lt_min r.isLt (hr.trans_lt v.isLt)))
  constructor
  · simp only [selected,if_pos hi,if_pos hi',Requests.lengths,hw]
  · simp only [Requests.midpoint,hw,seek_past _ _ _ he,← hr]

theorem agree (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J)
    (r : Fin (walks s b)) (v : Fin (walks s' b')) (hr : r.val = v.val)
    (u : Slot (steps U)) :
    readout t F p K hk y ((i,r),u) = readout t G q J hj z ((i,v),u) := by
  obtain ⟨hl,hm⟩ := shared t F G hk hj h hi hi' r v hr
  have ha := h.reply i hi hi' r v hr
  simp only [readout,Budget.Cut.ask,Budget.active,mem_filter,mem_univ,search,
    hl,hr,h.rule i hi hi',hm,Search.run,queries,ha]

/-- Use the numerical walk index for comparing actual record entries.
Both absent walks and padded slots are omitted. -/
def entry (p : Fin x.size → Rule d) (y : Replies x.size (walks s b) U)
    (i : Fin x.size) (r : ℕ) (u : Slot (steps U)) : Option (Probe (steps U) × Reply) :=
  if hr : r < walks s b then
    Padding.strip (record (readout t F p K hk) univ y) ((i,⟨r,hr⟩),u)
  else none

theorem entry_eq (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J) :
    entry t F hk p y i = entry t G hj q z i := by
  funext r u
  unfold entry
  split_ifs with hr hv hv
  · have hm := agree t F G hk hj h hi hi' ⟨r,hr⟩ ⟨r,hv⟩ rfl u
    have ha := h.reply i hi hi' ⟨r,hr⟩ ⟨r,hv⟩ rfl u
    simp only [Padding.strip,record,mem_univ,if_true,hm,ha]
  · have hn := extra t F G hk hj p y hi hi' ⟨r,hr⟩ (le_of_not_gt hv) u
    simp only [Padding.strip,record,mem_univ,if_true,hn]
  · have hn := extra t G F hj hk q z hi' hi ⟨r,hv⟩ (le_of_not_gt hr) u
    simp only [Padding.strip,record,mem_univ,if_true,hn]
  · rfl

omit F G hk hj h

theorem Compatible.refl (x : Requests) (K J : Finset (Fin x.size))
    (p : Fin x.size → Rule d) (y : Replies x.size R U) : Compatible x K J p p y y := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro i _ _ r v he u
  rw [Fin.ext he]

include F G hk hj in
/-- For the transfer of one test, agreement is required only on the
pivot path of its mark. Other shared pivots can have different data. -/
theorem one_path (hi : i ∈ x.kept K) (hi' : i ∈ x.kept J)
    (hp : Compatible x {i} {i} p q y z) :
    proxy x p t m y i = proxy x q t m z i ∧
      entry t F hk p y i = entry t G hj q z i := by
  have h₁ : ({i} : Finset (Fin x.size)).card ≤ s := by simpa using Nat.succ_le_of_lt F.pos
  have h₂ : ({i} : Finset (Fin x.size)).card ≤ s' := by simpa using Nat.succ_le_of_lt G.pos
  have hm := x.subset_kept {i} (mem_singleton_self i)
  refine ⟨same t F G h₁ h₂ hp hm hm,?_⟩
  exact (entry_eq t F F hk h₁ (Compatible.refl ..) hi hm).trans
    ((entry_eq t F G h₁ h₂ hp hm hm).trans
      (entry_eq t G G h₂ hj (Compatible.refl ..) hm hi'))

end
end IntervalSums.Comparison.Pivot.Band.CrossBudget
