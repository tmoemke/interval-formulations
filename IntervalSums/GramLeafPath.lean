/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalDescriptor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Certifying a subdivision path at its last step

Splitting is hereditary towards the root. A proposed nonempty path
therefore needs just two counts, at the final cell and at its parent.
The first bit selects one of the two unconditional root cells.
-/
namespace IntervalSums.Anchor.Subdivision.Slice
open Classical Finset
noncomputable section

variable {n a D d f L : ℕ} {z : ℕ → ℝ} {g : ℝ} {c : Cell}
    {s : Finset ℕ} {x : Shape} {b : ℕ → Cell} {i : ℕ}

def enclosed (n : ℕ) (z : ℕ → ℝ) (c : Cell) :=
  (range n).filter (fun j => c.Contains (z j))

theorem mem_enclosed {j : ℕ} : j ∈ enclosed n z c ↔ j < n ∧ c.Contains (z j) := by
  simp [enclosed]

theorem follow_contains {v : ℝ} {p : List Bool} (h : (follow c p).Contains v) :
    c.Contains v :=
  ⟨(inside c p).1.trans h.1,h.2.trans_le (inside c p).2⟩

theorem shrink (n : ℕ) (z : ℕ → ℝ) (c : Cell) (p : List Bool) :
    enclosed n z (follow c p) ⊆ enclosed n z c := by
  intro j hj
  exact mem_enclosed.mpr ((mem_enclosed.mp hj).imp_right follow_contains)

theorem hereditary (p : List Bool)
    (h : need D a (d+p.length) g (enclosed n z (follow c p)) (follow c p)) :
    need D a d g (enclosed n z c) c := by
  have hs := shrink n z c p
  have hc := card_le_card hs
  have hw : (follow c p).width ≤ c.width := by
    linarith [(inside c p).1,(inside c p).2]
  refine ⟨h.1.mono hs, h.2.1.trans_le hw,?_⟩
  rcases h.2.2 with he | ⟨he,hg⟩
  · exact Or.inl (by omega)
  · refine Or.inr ⟨he.trans_le hc,hg.trans_le ?_⟩
    have := c.nonneg
    gcongr

theorem left_set (n : ℕ) (z : ℕ → ℝ) (c : Cell) :
    Lset (enclosed n z c) z c = enclosed n z (left c) := by
  ext j
  simp only [Lset,mem_filter,mem_enclosed,takeLeft]
  exact ⟨fun h => ⟨h.1.1,(half_contains h.1.2).1 h.2⟩,fun h =>
    ⟨⟨h.1,follow_contains (p := [false]) h.2⟩,h.2.2⟩⟩

theorem right_set (n : ℕ) (z : ℕ → ℝ) (c : Cell) :
    Rset (enclosed n z c) z c = enclosed n z (right c) := by
  ext j
  simp only [Rset,mem_filter,mem_enclosed,takeLeft]
  exact ⟨fun h => ⟨h.1.1,(half_contains h.1.2).2 h.2⟩,fun h =>
    ⟨⟨h.1,follow_contains (p := [true]) h.2⟩,not_lt.mpr h.2.1⟩⟩

def stopped (n : ℕ) (z : ℕ → ℝ) (D a d : ℕ) (g : ℝ) (c : Cell) (p : List Bool) :=
  ¬ need D a (d+p.length) g (enclosed n z (follow c p)) (follow c p) ∧
  (p ≠ [] → need D a (d+p.dropLast.length) g
    (enclosed n z (follow c p.dropLast)) (follow c p.dropLast))

def branch (c : Cell) (j : Bool) := if j then right c else left c

theorem follow_cons (c : Cell) (j : Bool) (p : List Bool) :
    follow c (j::p) = follow (branch c j) p := by cases j <;> rfl

theorem stopped_cons (h : need D a d g (enclosed n z c) c) (j : Bool) (p : List Bool) :
    stopped n z D a d g c (j::p) ↔ stopped n z D a (d+1) g (branch c j) p := by
  by_cases he : p = []
  · subst p
    simp [stopped,follow_cons,follow,h]
  · simp only [stopped,List.dropLast_cons_of_ne_nil he,follow_cons,List.length_cons,
      List.cons_ne_nil,ne_eq,not_false_eq_true,true_implies,he,add_assoc,add_comm 1]

private theorem fork_iff {v : ℝ} {x y : Shape} (hv : c.Contains v) (j : Bool)
    (p : List Bool) :
    locate v c (.fork x y) = j::p ↔ (branch c j).Contains v ∧
      locate v (branch c j) (if j then y else x) = p := by
  by_cases he : v < (right c).lo
  · have hl := (half_contains hv).1 he
    have hr : ¬ (right c).Contains v := fun h => he.not_ge h.1
    cases j <;> simp [locate,he,branch,hl,hr]
  · have hr := (half_contains hv).2 he
    have hl : ¬ (left c).Contains v := fun h => he h.2
    cases j <;> simp [locate,he,branch,hl,hr]

theorem locate_iff (hb : Builds z D a L g d f s c x b) (hs : s = enclosed n z c)
    {v : ℝ} (hv : c.Contains v) (p : List Bool) :
    locate v c x = p ↔ (follow c p).Contains v ∧ stopped n z D a d g c p := by
  induction hb generalizing p with
  | @leaf d f s c h =>
    subst s
    cases p with
    | nil => simp [locate,follow,stopped,hv,h]
    | cons j p =>
      have hn : ¬stopped n z D a d g c (j::p) :=
        fun hp => h (hereditary _ (hp.2 (List.cons_ne_nil j p)))
      simp [locate,hn]
  | @fork d f s c x y b e h hl hr ih jh =>
    subst s
    cases p with
    | nil => simp [locate,stopped,follow,h]; split <;> simp
    | cons j p =>
      rw [fork_iff hv,follow_cons,stopped_cons h]
      by_cases hj : (branch c j).Contains v
      · rw [and_iff_right hj]
        cases j
        · exact ih (left_set ..) hj p
        · exact jh (right_set ..) hj p
      simp only [hj,false_and,false_iff]
      exact fun he => hj (follow_contains he.1)

def final (n : ℕ) (z : ℕ → ℝ) (D a : ℕ) (g : ℝ) (c : Cell) (p : List Bool) :=
  p ≠ [] ∧ ¬ need D a (p.length-1) g (enclosed n z (follow c p)) (follow c p) ∧
  (1 < p.length → need D a (p.dropLast.length-1) g
    (enclosed n z (follow c p.dropLast)) (follow c p.dropLast))

theorem final_cons (j : Bool) (p : List Bool) :
    final n z D a g c (j::p) ↔ stopped n z D a 0 g (branch c j) p := by
  by_cases he : p = []
  · subst p
    simp [final,stopped,follow_cons]
  · have hp : 0 < p.length := List.length_pos_iff.mpr he
    simp [final,stopped,follow_cons,he,List.dropLast_cons_of_ne_nil he,hp]

theorem witness_locate_iff (W : Witness z D a L f n g c) {v : ℝ}
    (hv : c.Contains v) (p : List Bool) :
    locate v c (.fork W.l W.r) = p ↔ (follow c p).Contains v ∧ final n z D a g c p := by
  have he : range n = enclosed n z c :=
    (filter_eq_self.mpr fun i hi => W.inside i (mem_range.mp hi)).symm
  cases p with
  | nil => simp [locate,final]; split <;> simp
  | cons j p =>
    rw [fork_iff hv,follow_cons,final_cons]
    by_cases hj : (branch c j).Contains v
    · rw [and_iff_right hj]
      cases j
      · exact locate_iff W.hl (by rw [he,left_set]) hj p
      · exact locate_iff W.hr (by rw [he,right_set]) hj p
    simp only [hj,false_and,false_iff]
    exact fun h => hj (follow_contains h.1)

open Comparison.Pivot.Band in
theorem leaf_path_iff (W : Witness z D a L f (perfect a).size g c)
    (hi : i < (perfect a).size) (p : List Bool) :
    W.path i = p ↔ (follow c p).Contains (z i) ∧ final (perfect a).size z D a g c p :=
  witness_locate_iff W (W.inside i hi) p

end
end IntervalSums.Anchor.Subdivision.Slice
