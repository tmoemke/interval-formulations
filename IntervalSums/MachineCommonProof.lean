/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCommonCompile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Distinct printed product rules and their exact size bound

The arc name resolves parallel arcs. The original rule and first
vertex, together with the emitted list, recover the plan uniquely.
-/

namespace IntervalSums.Machine.Common.Data
open CutCommonWord
open Words.Lists.Input (frame_inj rows_injective)
variable (d : Data)

theorem tuple_inj : Function.Injective d.tuple := by
  rintro ⟨s,u,v⟩ ⟨s',u',v'⟩ h
  obtain ⟨hs,hv⟩ := frame_inj h
  obtain ⟨hu,hv⟩ := frame_inj hv
  exact Prod.ext (d.state_inj hs) (Prod.ext (d.vertex_inj hu) (d.vertex_inj hv))

theorem stateRow_inj : Function.Injective d.productState :=
  fun _ _ h => d.tuple_inj (frame_inj h).1

theorem emitted_inj : Function.Injective d.emitted := by
  intro a b h
  cases a <;> cases b
  · exact congrArg Sum.inl (d.tuple_inj (frame_inj h).2)
  · exact absurd (frame_inj h).1 (by decide)
  · exact absurd (frame_inj h).1 (by decide)
  · exact congrArg Sum.inr (d.arc_inj (frame_inj h).2)

theorem ruleRow_inj : Function.Injective d.productRule := by
  rintro ⟨t,u,p⟩ ⟨t',u',p'⟩ h
  obtain ⟨ht,hh⟩ := frame_inj h
  obtain ⟨hs,hp⟩ := frame_inj hh
  have ht' : t = t' := d.rule_inj ht
  have hu : u = u' := congrArg (fun s => s.2.1) (d.tuple_inj hs)
  subst t' u'
  have he : emit d.H (d.G.parts t) u p = emit d.H (d.G.parts t) u p' :=
    List.map_injective_iff.mpr d.emitted_inj (rows_injective hp)
  rw [emit_injective _ _ _ he]

theorem state_count [Fintype d.S] [Fintype d.V] :
    (d.allStates.data.map d.productState).length = Fintype.card d.S * Fintype.card d.V^2 := by
  rw [List.length_map,show d.allStates.data.length = _ from d.allStates.read.length,card_states]

theorem rule_count [Fintype d.T] [Fintype d.V] [Fintype d.E] [Nonempty d.V]
    {δ r : Nat} (h : OutdegreeLE d.H δ) (hr : ∀ t, (d.G.parts t).length ≤ r) :
    (d.allRules.data.map d.productRule).length ≤
      Fintype.card d.T * Fintype.card d.V * max (Fintype.card d.V) δ ^ r := by
  rw [List.length_map,show d.allRules.data.length = _ from d.allRules.read.length]
  exact rule_card h hr

theorem nodup :
    (d.allStates.data.map d.productState).Nodup ∧ (d.allRules.data.map d.productRule).Nodup :=
  ⟨d.allStates.nodup.map d.stateRow_inj,d.allRules.nodup.map d.ruleRow_inj⟩

end IntervalSums.Machine.Common.Data
