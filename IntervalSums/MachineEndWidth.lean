/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAnchorMass
public import IntervalSums.MachineDyadicMax
public import IntervalSums.MachineDistinctRows
public import IntervalSums.MachinePathOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Determining the endpoint bound from the request

Only heights attained by an input query can contribute. At each such
height, one list contains both endpoints of every incident interval.
Removing duplicate cut indices before counting treats a shared cut
the same way regardless of which side of an interval it belongs to.
-/

namespace IntervalSums.Machine.GramLP.Endpoint
open TurnRead.Physical Finset
noncomputable section

section
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
local notation "L" => Scale.levels p.P p.model

def width := univ.sup (fun i => (anchorSet p.P.query L ((L).height i)).card)

theorem width_le {K : ℕ} (ha : HeightCap p.P.query L K) : width p ≤ K :=
  Finset.sup_le fun i _ => ha ((L).height i)

theorem width_valid : HeightCap p.P.query L (width p) := by
  intro h
  by_cases e : (anchorSet p.P.query L h).Nonempty
  · obtain ⟨_,hu⟩ := e
    obtain ⟨j,hj,_⟩ := mem_image.mp hu
    rw [← (mem_filter.mp hj).2]
    exact le_sup (f := fun i => (anchorSet p.P.query L ((L).height i)).card)
      (mem_univ j.1)
  simp [not_nonempty_iff_eq_empty.mp e]

theorem width_bounds : 2 ≤ width p ∧ width p ≤ min (n+1) (2 * Fintype.card I) := by
  refine ⟨?_,width_le p (HeightCap.automatic _ _)⟩
  let i : I := Classical.choice inferInstance
  let h := (L).height i
  have ha : (p.P.query i).a.val ∈ anchorSet p.P.query L h :=
    anchorSet_mem _ _ (i,false) rfl
  have hb : (p.P.query i).b.val ∈ anchorSet p.P.query L h :=
    anchorSet_mem _ _ (i,true) rfl
  have hg := Finset.one_lt_card.mpr
    ⟨(p.P.query i).a.val,ha,(p.P.query i).b.val,hb,Nat.ne_of_lt (p.P.query i).lt⟩
  exact Nat.le_trans hg (width_valid p h)

def atHeight (h : ℕ) := p.qs.data.filter (fun j => decide (p.d.level p.ε p.qs j = h))

def listed (h : ℕ) := (atHeight p h).flatMap (fun j =>
  [p.d.endpoints (j,false),p.d.endpoints (j,true)])

theorem count_eq (h : ℕ) :
    (listed p h).dedup.length = (anchorSet p.P.query L h).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  apply congrArg Finset.card
  ext t
  rw [List.mem_toFinset,List.mem_dedup,listed,List.mem_flatMap,anchorSet,mem_image]
  constructor
  · rintro ⟨j,hj,ht⟩
    have e : (L).height j = h := (p.anchor_level j).symm.trans
      (of_decide_eq_true (List.mem_filter.mp hj).2)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with ht|ht
    · exact ⟨(j,false),mem_filter.mpr ⟨mem_univ _,e⟩,(p.anchor_position _).symm.trans ht.symm⟩
    · exact ⟨(j,true),mem_filter.mpr ⟨mem_univ _,e⟩,(p.anchor_position _).symm.trans ht.symm⟩
  · rintro ⟨⟨j,b⟩,hj,ht⟩
    have e := (p.anchor_level j).trans (mem_filter.mp hj).2
    refine ⟨j,List.mem_filter.mpr ⟨p.qs.complete j,decide_eq_true e⟩,?_⟩
    have u := ((p.anchor_position (j,b)).trans ht).symm
    cases b <;> simp [u]

end

variable {ι : Type} {R n t : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

theorem count_pt (h : PT R x (fun i => (p i).input)) (ht : PT R x (fun i => ticks (t i))) :
    PT R x (fun i => field
      (anchorSet (p i).P.query (Scale.levels (p i).P (p i).model) (t i)).card) := by
  let l := fun i => (p i).qs.data
  let ix := fun j : StepIndex l => j.1
  have g := entries h
  have u := g.localInput
  have f := g.filterRows (fun i j => decide ((p i).d.level (p i).ε (p i).qs j = t i))
    (u.left.left.countNat.decNatEq (u.right.comp (ht.pull ix)).countNat)
  have a := f.localInput
  have z : PT R x (fun i => table field (listed (p i) (t i))) :=
    f.bindRows (fun i j => [(p i).d.endpoints (j,false),(p i).d.endpoints (j,true)])
      (a.left.right.right.left.pair (a.left.right.right.right.pair (PT.const a.input [])))
  exact (z.dedupRows fun _ _ _ => Path.Counter.field_inj).size.countNat.eq
    (fun i => congrArg field (count_eq (p i) (t i)))

theorem width_pt (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => field (width (p i))) := by
  let l := fun i => (p i).qs.data
  let ix := fun j : StepIndex l => j.1
  have g := entries h
  have u := g.localInput
  have c := count_pt (p := fun j => p (ix j)) (u.right.comp (h.pull ix)) u.left.left
  have k := g.tabulate (fun i j => field
    (anchorSet (p i).P.query (Scale.levels (p i).P (p i).model) ((p i).d.level (p i).ε (p i).qs j)).card) c
  simp only [Request.anchor_level] at k
  exact k.supNat (fun i => (p i).qs.complete)
end
end IntervalSums.Machine.GramLP.Endpoint
