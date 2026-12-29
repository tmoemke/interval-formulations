/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Agreement of address laws across a grid edge

Two nodes may compute different patterns from their own physical headers.
Only the addresses of the requested target height inside the child's
span affect its law. Equal unnormalized entries also force the same
choice of padding when that span has zero total weight.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Schedule
open Classical Decorated Flow GridFit
noncomputable section

variable {m n H D : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    (d d' : Schedule P H D m B)
    (hl : d.levels = d'.levels) (hw : d.weight = d'.weight)
    (v : State n H D S B) (u : Role m)

include hl hw

/-- Agreement at the target height identifies the entire address group. -/
theorem group_eq_level
    (hp : ∀ z, RankData.level P d.levels z = height v.1.level.val u →
      d.pattern z = d'.pattern z) :
    d.group v u = d'.group v u := by
  simp only [group,← hl,← hw]
  congr 1
  funext z
  exact propext (and_congr_right fun hz => by rw [hp z hz])

theorem entry_eq_on
    (hp : ∀ z, RankData.level P d.levels z = height v.1.level.val u →
      v.1.lo.val ≤ (P.addr z).cut.val → (P.addr z).cut.val ≤ v.1.hi.val →
      d.pattern z = d'.pattern z) :
    (d.group v u).entry v.1.lo.val (v.1.hi.val+1) =
      (d'.group v u).entry v.1.lo.val (v.1.hi.val+1) := by
  funext z
  have ha : (d.group v u).active v.1.lo.val (v.1.hi.val+1) z ↔
      (d'.group v u).active v.1.lo.val (v.1.hi.val+1) z := by
    simp only [PairAddress.active,group,← hl,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨he,h⟩,a,b⟩
      exact ⟨⟨he,(hp z he a b).symm.trans h⟩,a,b⟩
    · rintro ⟨⟨he,h⟩,a,b⟩
      exact ⟨⟨he,(hp z he a b).trans h⟩,a,b⟩
  simp only [PairAddress.entry,ha]
  simp only [group,hw]

variable [Fintype Z]

theorem total_eq_on
    (hp : ∀ z, RankData.level P d.levels z = height v.1.level.val u →
      v.1.lo.val ≤ (P.addr z).cut.val → (P.addr z).cut.val ≤ v.1.hi.val →
      d.pattern z = d'.pattern z) :
    d.total v u = d'.total v u := by
  simp only [total,PairAddress.total,d.entry_eq_on d' hl hw v u hp]

theorem address_eq_on
    (hp : ∀ z, RankData.level P d.levels z = height v.1.level.val u →
      v.1.lo.val ≤ (P.addr z).cut.val → (P.addr z).cut.val ≤ v.1.hi.val →
      d.pattern z = d'.pattern z) :
    d.address v u = d'.address v u := by
  have ht := d.total_eq_on d' hl hw v u hp
  unfold total at ht
  unfold address PairAddress.law
  by_cases h : 0 < (d.group v u).total v.1.lo.val (v.1.hi.val+1)
  · rw [dif_pos h,dif_pos (h.trans_eq ht)]
    congr 1
    rw [ht,d.entry_eq_on d' hl hw v u hp]
  · rw [dif_neg h,dif_neg (by rwa [← ht])]
    rfl

theorem address_eq_level
    (hp : ∀ z, RankData.level P d.levels z = height v.1.level.val u →
      d.pattern z = d'.pattern z) :
    d.address v u = d'.address v u :=
  d.address_eq_on d' hl hw v u (fun z hz _ _ => hp z hz)

variable {v} {s : State n H D S B} (he : s.1.level.val = v.1.level.val + 1)
    (j : Linked m)
include he

omit [Fintype Z] in
theorem group_parent_level
    (hp : ∀ z, RankData.level P d.levels z = height v.1.level.val j.val →
      d.pattern z = d'.pattern z) :
    d.group s (parent j) = d'.group v j.val :=
  (d.group_parent s he j).trans (d.group_eq_level d' hl hw v j.val hp)

theorem address_parent_on
    (hp : ∀ z, RankData.level P d.levels z = height v.1.level.val j.val →
      v.1.lo.val ≤ (P.addr z).cut.val → (P.addr z).cut.val ≤ v.1.hi.val →
      d.pattern z = d'.pattern z) :
    (d.group s (parent j)).law v.1.lo.val (v.1.hi.val+1) = d'.address v j.val := by
  rw [d.group_parent s he j]
  exact d.address_eq_on d' hl hw v j.val hp

theorem address_parent_level
    (hp : ∀ z, RankData.level P d.levels z = height v.1.level.val j.val →
      d.pattern z = d'.pattern z) :
    (d.group s (parent j)).law v.1.lo.val (v.1.hi.val+1) = d'.address v j.val :=
  d.address_parent_on d' hl hw he j (fun z hz _ _ => hp z hz)

end
end IntervalSums.Upper.NamedKey.PatternRoles.Schedule
