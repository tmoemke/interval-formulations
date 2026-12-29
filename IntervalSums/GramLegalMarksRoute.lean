/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalTallyPlan
public import IntervalSums.GramSliceRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One verifier per occupied block in an arbitrary legal tree

Along a pending threshold the low cut of the tuple can change, but
its rank block at the starting height cannot change. Therefore we
can sum a function of that block either at the starts of the routes
or at their verifying tuples.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.MarkRoute
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions RankData Direct Enlarged
  Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {R : RankData n V.H}
    {T x y : Flow.Tree (Choice P V k)}
    (ht : (base P V k).Accepted T) (hr : ∀ c, R.r c = rank T c)
    (h z : ℕ) (f : ℕ → ℝ)

local notation "Tuple" => Choice P V k
local notation "G₀" => base P V k
local notation "index" => fun v : Tuple => R.index h (src v).1.lo

include ht in
omit [DecidableEq (Choice P V k)] in
private theorem valid (hx : x ∈ T.subtrees) : (G₀).Valid (src x.top) x := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
  subst x
  exact Flow.Tree.valid_subtree ht.2 i

include ht hr

private theorem parent {b : Bool} (hx : x ∈ T.subtrees)
    (hc : paymentChild x.branches b = some y) (hy : active id h z (src y.top)) :
    (index) x.top = (index) y.top := by
  have he : Route.carries G₀ (active id h z) x.top (Wire.side b) :=
    ⟨_,by rw [payment_port (valid ht hx) b,hc]; rfl,hy⟩
  have ho : Route.onward G₀ (active id h z) x.top := by
    cases b
    · exact Or.inl he
    exact Or.inr he
  have hp : (src x.top).1.level.val ≤ h ∧ (src x.top).2 ≠ none := by
    rcases (branching id h z (Flow.TreeGram.Automaton.turn_tracks k) x.top).1 ho with hs|⟨u,hu,ha⟩
    · exact ⟨hs.1.le,Option.isSome_iff_ne_none.mp hs.2⟩
    rw [← Option.some.inj hu] at ha
    obtain ⟨v,hv,hp⟩ := ha
    change (src x.top).2 = some v at hv
    exact ⟨hp.1.le,by rw [hv]; simp⟩
  have hm : y ∈ x.subtrees := payment_mem (by cases x <;> exact List.mem_cons_self) hc
  obtain ⟨hl,hu⟩ := Flow.TreeGram.Automaton.subtree_span (valid ht hx) hm
  have hb := (Ordinary.node_rectangle (forget_valid (valid ht (payment_mem hx hc)))).1
  obtain ⟨_,_,_,ha⟩ := canonical_subtree ht hr (Flow.Tree.count_top_of_mem_subtrees hx) hp.2
  have hi := (ha.fibre (src y.top).1.lo).mpr ⟨hl,Nat.lt_succ_of_le (hb.trans hu)⟩
  dsimp only
  rw [← Nat.add_sub_of_le hp.1,RankData.index_add,RankData.index_add,hi]

local notation "recv" => fun v : Tuple => if active id h z (src v) then f ((index) v) else 0
local notation "pass" => fun v : Tuple => fun b => if Route.carries G₀
  (active id h z) v (Wire.side b) then f ((index) v) else 0

private theorem side (hx : x ∈ T.subtrees) (b : Bool) :
    (pass) x.top b = ((paymentChild x.branches b).map (fun y => (recv) y.top)).getD 0 := by
  simp only [Route.carries,payment_port (valid ht hx) b]
  cases hc : paymentChild x.branches b with
  | none => simp
  | some y =>
    simp only [Option.map_some,Option.some.injEq,exists_eq_left',Option.getD_some]
    split
    · rename_i hyes
      rw [if_pos (show active id h z (src y.top) from hyes)]
      exact congrArg f (parent ht hr h z hx hc hyes)
    rename_i hno
    exact (if_neg (show ¬ active id h z (src y.top) from hno)).symm

theorem total (hh : h ≤ V.H+1) :
    T.total (fun v => if source h (src v) then f ((index) v) else 0) =
      T.total (fun v => if verifies id h z v then f ((index) v) else 0) := by
  refine telescope_total T _ _ (recv) ?_ ?_
  · intro x hx
    have hc : x.childSum (fun y => (recv) y.top) = (pass) x.top false + (pass) x.top true := by
      rw [side ht hr h z f hx false,side ht hr h z f hx true]
      cases x <;> simp [Flow.Tree.childSum,Flow.Tree.branches,paymentChild]
    have hn : source h (src x.top) → ¬ active id h z (src x.top) := by
      rintro hs ⟨_,_,hp⟩
      exact hp.1.ne hs.1
    have hb := branching id h z (Flow.TreeGram.Automaton.turn_tracks k) x.top
    have hu : Route.onward G₀ (active id h z) x.top →
        source h (src x.top) ∨ active id h z (src x.top) := by
      intro he
      rcases hb.1 he with hs|⟨u,hu,ha⟩
      · exact Or.inl hs
      rw [← Option.some.inj hu] at ha
      exact Or.inr ha
    have hu' : Route.carries G₀ (active id h z) x.top .left →
        ¬ Route.carries G₀ (active id h z) x.top .right := hb.2
    have hv : verifies id h z x.top ↔
        (source h (src x.top) ∨ active id h z (src x.top)) ∧
        ¬ Route.onward G₀ (active id h z) x.top := Iff.rfl
    rw [hc]
    simp only [hv,Route.onward,Wire.side] at hu ⊢
    by_cases hl : Route.carries G₀ (active id h z) x.top .left
    · rcases hu (Or.inl hl) with hs|hs
      · simp [hl,hu' hl,hs,hn hs]
      simp [hl,hu' hl,hs,mt hn (not_not.mpr hs)]
    by_cases hr : Route.carries G₀ (active id h z) x.top .right
    · rcases hu (Or.inr hr) with hs|hs
      · simp [hl,hr,hs,hn hs]
      simp [hl,hr,hs,mt hn (not_not.mpr hs)]
    by_cases hs : source h (src x.top)
    · simp [hl,hr,hs,hn hs]
    simp [hl,hr,hs]
  · have hh' : (src T.top).1.level.val = V.H + 1 := ht.1.1.1
    exact if_neg fun ⟨_,_,hp⟩ => (hh.trans hh'.ge).not_gt hp.1

theorem verifier_count (l : Fin (V.H+1)) (c : Fin (n+1)) (z : ℕ) :
    T.total (fun v => if verifies id l.val z v ∧
      R.index l.val (src v).1.lo = R.index l.val c then (1:ℝ) else 0) = 1 := by
  let g (j : ℕ) : ℝ := if j = R.index l.val c then 1 else 0
  have he := total ht hr l.val z g l.isLt.le
  let a := fun _ : Fin (2^k) => (1:ℝ)
  have hc := read id c a (carries k) le_rfl l.isLt.le ht
  refine Eq.trans ?_ (he.symm.trans (Eq.trans ?_ hc))
  · simp only [g,ite_and]
  rw [← T.sum_nodes,← T.sum_nodes]
  refine sum_congr rfl fun j _ => ?_
  let v := T.tupleAt j
  change (if source l.val (src v) then g (R.index l.val (src v).1.lo) else 0) =
    Decorated.observe (localRead id l.val c.val a) v
  have hj : 0 < T.count v := Flow.Tree.count_top_of_mem_subtrees (List.get_mem T.subtrees j)
  by_cases hs : source l.val (src v)
  · obtain ⟨_,_,_,ha⟩ := canonical_subtree ht hr hj (Option.isSome_iff_ne_none.mp hs.2)
    have iff : R.index l.val (src v).1.lo = R.index l.val c ↔
        (src v).1.lo.val ≤ c.val ∧ c.val ≤ (src v).1.hi.val := by
      rw [← hs.1,eq_comm,ha.fibre,Nat.lt_succ_iff]
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (Option.isSome_iff_ne_none.mp hs.2)
    rw [if_pos hs]
    have hl := hs.1
    dsimp only at hb hl
    simp only [g,iff,a,Decorated.observe,localRead,hb,hl,true_and,Nat.lt_succ_iff]
  rw [if_neg hs]
  cases hb : (src v).2 with
  | none => dsimp only at hb; simp only [Decorated.observe,hb]
  | some b =>
    have hn : (src v).1.level.val ≠ l.val := fun h => hs ⟨h,Option.isSome_iff_ne_none.mpr (by rw [hb]; simp)⟩
    dsimp only at hb hn
    simp only [Decorated.observe,localRead,hb,hn,false_and,if_false]

end
end IntervalSums.TurnRead.Physical.Build.Closed.MarkRoute
