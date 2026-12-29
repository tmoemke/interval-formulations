/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointSource
public import IntervalSums.PhysicalVerifier

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Integral joint entries of a subdivision

A point assignment contributes one to exactly one raw answer on each
request. The same subdivision fixes the answers on the retained pivot
paths. Consequently all joint consistency checks hold, also for repeated
coordinates and on the empty selection.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Pivot.Band.Indexed Labels.Multi Labels.Multi.Joint Flow.Transcript
noncomputable section

variable {z : ℕ → ℝ} {a D d f U : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z) (s b h : ℕ)
    (t : Seed U hU)

def rawAnswer (i : Fin (perfect a).size) := (W.leaf hz i,W.value hz i)

theorem answer_sorted (i j : Fin (perfect a).size) (hij : (perfect a).leftOf i j) :
    rawRead (x := perfect a) (profile a D d f c) i (W.rawAnswer hz i) ≤
    rawRead (x := perfect a) (profile a D d f c) j (W.rawAnswer hz j) := by
  change (profile a D d f c).V (W.leaf hz i) (W.value hz i) ≤
    (profile a D d f c).V (W.leaf hz j) (W.value hz j)
  rcases W.ordered hz hij with he|he
  · rw [he]
    exact (profile a D d f c).mono _ (W.value_order hz hij he)
  exact he.2 _ _

def jointEntry (p : Keys (perfect a) h d (LeafName (perfect a).size D f) ×
    Index (perfect a) s b U ((header a D d f c).Data a (x := perfect a))) :=
  Panel.truth h (W.rawAnswer hz) p.1 * compress (W.rows hz s b t) p.2

theorem feasible_joint :
    Feasible (localSpace (profile a D d f c) (admitPaths a D d f c) t s b h)
      (W.jointEntry hz s b h t) := by
  have hg := equations ((profile a D d f c).forget (admitPaths a D d f c))
    (W.rows hz s b t) (W.usesForget hz s b t)
  have he : Feasible (space ((profile a D d f c).forget (admitPaths a D d f c)) s b U)
      (compress (W.rows hz s b t)) := ⟨hg.nonneg,hg.linear⟩
  apply ((raw_point (perfect a).leftOf (rawRead (profile a D d f c)) h
    (W.rawAnswer hz) (W.answer_sorted hz)).pair he).enforce
  rintro ⟨q,r⟩ hp
  have hq := pos_of_mul_pos_left hp (he.nonneg r)
  have hr := pos_of_mul_pos_right hp hq.le
  unfold Panel at q
  rcases q with _ | ⟨K,y⟩
  · exact (lt_irrefl _ hq).elim
  simp only [Panel.truth] at hq
  split at hq
  · rename_i hy
    subst y
    rcases r with _ | ⟨J,u,e⟩
    · exact (lt_irrefl _ hr).elim
    obtain ⟨_,⟨hk,hu⟩,ha⟩ := (W.honest hz s).witness
      (E := Honest.accepts (Honest.responses (perfect a) s b t (fun _ => W.value hz))
        ((W.honest hz s).holds J.val u) e.val) hr
    subst u
    constructor
    · intro i j hij hij'
      exact W.value_order hz hij hij'
    intro i hi
    constructor
    · exact (W.name_full hz i.val).symm.trans
        ((profile a D d f c).name_forget _ (subset_univ J.val) (W.full hz) i.val hi)
    intro l j q p hp
    exact ha ((i.val,l),j) q p hp
  · exact (lt_irrefl _ hq).elim

end
end IntervalSums.Anchor.Subdivision.Witness
