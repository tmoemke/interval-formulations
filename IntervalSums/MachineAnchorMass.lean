/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAnchorSelect
public import IntervalSums.CorollaryCells

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The mass on a layer is at most the number of distinct anchors -/
namespace IntervalSums.Machine.GramLP.Request
open TurnRead.Physical Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions
open scoped Classical
noncomputable section

variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
open Finset
local notation "L" => Scale.levels p.P p.model

theorem anchor_level (i : I) : p.d.level p.ε p.qs i = (L).height i :=
  p.d.level_eq _ _ (p.d.matches _ _ p.hn p.he p.h1) i

omit [Fintype I] [Nonempty I] in
theorem anchor_position (j : I × Bool) : p.d.endpoints j = endpointPos p.P.query j :=
  p.d.endpoints_eq j

theorem incident_exists (h : ℕ) (u : anchorSet p.P.query L h) :
    ∃ j : I × Bool, p.incident h u.val = some j.1 ∧
      (L).height j.1 = h ∧ endpointPos p.P.query j = u.val := by
  obtain ⟨⟨v,b⟩,hv,he⟩ := mem_image.mp u.property
  have hh : p.d.level p.ε p.qs v = h := (p.anchor_level v).trans (mem_filter.mp hv).2
  have ht := (p.anchor_position (v,b)).trans he
  let l := p.qs.data.filter (p.hits h u.val)
  have hc : v ∈ l := List.mem_filter.mpr ⟨p.qs.complete v,decide_eq_true_iff.mpr ⟨hh,
    by cases b; exact Or.inl ht; exact Or.inr ht⟩⟩

  cases eq : l with
  | nil => simp [eq] at hc
  | cons a t =>
    have hm : a ∈ l := by simp [eq]
    have hg : p.incident h u.val = some a := by
      change l.head? = _
      rw [eq]; rfl
    have hz := (List.mem_filter.mp hm).2
    unfold hits at hz
    obtain ⟨hl,hr⟩ := decide_eq_true_iff.mp hz
    rcases hr with hr|hr
    · exact ⟨(a,false),hg,(p.anchor_level a).symm.trans hl,
        (p.anchor_position (a,false)).symm.trans hr⟩
    exact ⟨(a,true),hg,(p.anchor_level a).symm.trans hl,
      (p.anchor_position (a,true)).symm.trans hr⟩

def firstAt (h : ℕ) (u : anchorSet p.P.query L h) := (p.incident_exists h u).choose

theorem firstAt_spec (h : ℕ) (u : anchorSet p.P.query L h) :
    p.incident h u.val = some (p.firstAt h u).1 ∧ (L).height (p.firstAt h u).1 = h ∧
      endpointPos p.P.query (p.firstAt h u) = u.val := (p.incident_exists h u).choose_spec

def activeAt (h : ℕ) :=
  (anchorSet p.P.query L h).attach.image fun u => (p.firstAt h u).1

theorem active_of_chosen {i : I} {b : Bool} (hc : p.chosen i b) :
    i ∈ p.activeAt ((L).height i) := by
  let h := (L).height i
  let u : anchorSet p.P.query L h := ⟨endpointPos p.P.query (i,b),anchorSet_mem _ _ _ rfl⟩
  apply mem_image.mpr
  refine ⟨u,mem_attach _ _,?_⟩
  unfold chosen at hc
  rw [p.anchor_level,p.anchor_position] at hc
  exact Option.some.inj ((p.firstAt_spec h u).1.symm.trans hc)

theorem first_chosen (h : ℕ) (u : anchorSet p.P.query L h) :
    p.chosen (p.firstAt h u).1 (p.firstAt h u).2 := by
  obtain ⟨ha,hb,hc⟩ := p.firstAt_spec h u
  unfold chosen
  rw [p.anchor_level,hb,p.anchor_position]
  exact (congrArg (p.incident h) hc).trans ha

abbrev representativeHeight :=
  heights p.P p.model (fun i => (p.representative i : ℝ)) p.representative_nonneg true

theorem representative_unit (h : ℕ) (u : anchorSet p.P.query L h) :
    p.representativeHeight.weight h (p.firstAt h u) = 1 := by
  let i := (p.firstAt h u).1
  have hc : p.chosen i false ∨ p.chosen i true := by
    have hh := p.first_chosen h u
    cases he : (p.firstAt h u).2
    · exact Or.inl (he ▸ hh)
    exact Or.inr (he ▸ hh)
  change (if (L).height i = h then (p.representative i:ℝ) else _) = _
  rw [if_pos (p.firstAt_spec h u).2.1,representative,if_pos hc,Rat.cast_one]

theorem representative_mass {K : ℕ} (h : ℕ) (ha : HeightCap p.P.query L K) :
    p.representativeHeight.mass h ≤ K := by
  have hc : (p.activeAt h).card ≤ K :=
    card_image_le.trans (by rw [card_attach]; exact ha h)
  refine le_trans (b := ∑ i : I, if i ∈ p.activeAt h then (1:ℝ) else 0) ?_ ?_
  · unfold Heights.mass
    refine sum_le_sum ?_
    intro i _
    change (if (L).height i = h then (p.representative i:ℝ) else 0) ≤ _
    by_cases hi : (L).height i = h
    · rw [if_pos hi,← hi]
      by_cases hw : p.chosen i false ∨ p.chosen i true
      · rw [if_pos (hw.elim (p.active_of_chosen) (p.active_of_chosen))]
        exact p.representative_le i
      rw [representative,if_neg hw,Rat.cast_zero]
      exact ite_nonneg zero_le_one le_rfl
    rw [if_neg hi]
    exact ite_nonneg zero_le_one le_rfl
  rw [← sum_filter]
  simpa using Nat.cast_le (α := ℝ) |>.mpr hc

end
end IntervalSums.Machine.GramLP.Request
