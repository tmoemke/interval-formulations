/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesTurns
public import IntervalSums.PairAddress

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Positive address groups on the actual ports

The grouping is by target height and source pattern, and the same
addresses feed all the grids of a pattern. A port restricts this
group by its physical cuts. The group itself does not change.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Schedule
open Classical Decorated Flow Flow.System Finset GridFit
noncomputable section

variable {m n H D K : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    (d : Schedule P H D m B) (s : State n H D S B)

def group (u : Role m) : PairAddress P (Option Z) where
  w := d.weight
  keep z := RankData.level P d.levels z = height s.1.level.val u ∧ d.pattern z = u.2.1.val
  label := some
  empty := none

theorem group_parent {v : State n H D S B} (he : s.1.level.val = v.1.level.val + 1)
    (j : Linked m) : d.group s (parent j) = d.group v j.val := by
  simp only [group,he,height_parent]
  rfl

theorem serves_iff (u : Role m) (z : Z) :
    d.serves s u z ↔ s.2 ≠ none ∧
      0 < (d.group s u).entry s.1.lo.val (s.1.hi.val+1) z := by
  have he : 0 < (d.group s u).entry s.1.lo.val (s.1.hi.val+1) z ↔
      (d.group s u).active s.1.lo.val (s.1.hi.val+1) z ∧ d.weight z ≠ 0 := by
    unfold PairAddress.entry
    split <;> simp_all [abs_pos,group]
  rw [he]
  simp only [serves,PairAddress.active,group,Nat.lt_succ_iff]
  tauto

variable [Fintype Z]

def total (u : Role m) :=
  (d.group s u).total s.1.lo.val (s.1.hi.val+1)

theorem live_iff (u : Role m) :
    d.live s u ↔ Active (d.distances s) s.1.level.val u ∧ s.2 ≠ none ∧ 0 < d.total s u := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hs,hp⟩ := (d.serves_iff s u z).mp hz
    exact ⟨hs,hp.trans_le (single_le_sum
      (f := (d.group s u).entry s.1.lo.val (s.1.hi.val+1))
      (fun z _ => PairAddress.entry_nonneg _ _ _ z) (mem_univ z))⟩
  · rintro ⟨hs,hp⟩
    by_contra hn
    have hz : d.total s u = 0 := by
      apply sum_eq_zero
      intro z _
      exact le_antisymm (not_lt.mp fun ht => hn ⟨z,(d.serves_iff s u z).mpr ⟨hs,ht⟩⟩)
        (PairAddress.entry_nonneg _ _ _ z)
    exact hp.ne' hz

def address (u : Role m) :=
  (d.group s u).law s.1.lo.val (s.1.hi.val+1)

theorem support (u : d.Local s) :
    (d.address s u.val).Supports fun a => ∃ z, d.serves s u.val z ∧ some z = a := by
  have hs := ((d.live_iff s u.val).mp u.property).2
  intro j hj
  obtain ⟨z,hz,hw,ha⟩ := (d.group s u.val).law_support _ _ hs.2 j hj
  refine ⟨z,(d.serves_iff s _ _).mpr ⟨hs.1,?_⟩,ha⟩
  rw [PairAddress.entry,if_pos hz]
  exact abs_pos.mpr hw

/-- Both signs of the objective use the same normalized draw. -/
theorem signed_avg (u : Role m) (hs : s.2 ≠ none) (f : Z → ℝ) :
    d.total s u * (d.address s u).avg (PairAddress.signed d.weight f) =
      ∑ z, if d.serves s u z then d.weight z * f z else 0 := by
  rw [total,address,PairAddress.weighted]
  apply sum_congr rfl
  intro z _
  rw [d.serves_iff, and_iff_right hs]
  unfold PairAddress.entry
  split
  · change |d.weight z| * (if d.weight z < 0 then -f z else f z) =
      if 0 < |d.weight z| then d.weight z * f z else 0
    by_cases hw : d.weight z = 0
    · simp [hw]
    rw [if_pos (abs_pos.mpr hw)]
    split
    · rename_i h
      rw [abs_of_neg h,neg_mul_neg]
    · rename_i h
      rw [abs_of_nonneg (not_lt.mp h)]
  · simp

variable {s} {v : State n H D S B} {turn : B → Fin (2^K)}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {t : Tuple P X δ H D W} [DecidableEq (Tuple P X δ H D W)]
    {x : Flow.Tree (Tuple P X δ H D W)}

omit [Fintype Z] in
theorem group_port (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hd : d.distances = distancesAt m turn) (hx : (grammar P X δ H D W).Valid s x)
    (ht : 0 < x.count t) (i : Port) (hi : (grammar P X δ H D W).port t i = some v)
    (j : d.Incoming v) :
    d.group (src t) (d.atPort hK hw hd hx ht i hi j).val = d.group v j.val.val := by
  by_cases he : src t = v
  · subst v
    simp [atPort,fromSource]
  · have hh := (port_cases i hi).resolve_left he
    have hg := occupied hw hx ht hh
    obtain ⟨z,hz⟩ := j.property.2
    have hl := hz.1
    simp only [atPort,dif_neg he,atChild,dif_neg hl,fromChild,Function.Embedding.coeFn_mk]
    exact d.group_parent _ (hg.1 hl).2.1 j.val

theorem address_port (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hd : d.distances = distancesAt m turn) (hx : (grammar P X δ H D W).Valid s x)
    (ht : 0 < x.count t) (i : Port) (hi : (grammar P X δ H D W).port t i = some v)
    (j : d.Incoming v) :
    (d.group (src t) (d.atPort hK hw hd hx ht i hi j).val).law
      v.1.lo.val (v.1.hi.val+1) = d.address v j.val.val := by
  rw [d.group_port hK hw hd hx ht i hi j]
  rfl

end
end IntervalSums.Upper.NamedKey.PatternRoles.Schedule
