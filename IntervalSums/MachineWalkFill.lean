/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWalkLengths
public import IntervalSums.MachinePhysicalNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Packing the visible comparison records in one shared list -/
namespace IntervalSums.Machine.Physical.Walk
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Batch Budget Upper.Uniform Finset Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096


variable {P R U a s b : ℕ}

abbrev Plan (P R U : ℕ) := Cuts P R × (Fin R → Upper.Uniform.Request U)

def atName (K : Finset (Fin P)) (t : Plan P R U) (i : Fin P) (j : Fin R) :
    Upper.Uniform.Request U :=
  if i ∈ K then
    if h : j.val < diff t.1 i then t.2 (place t.1 i j h) else Request.empty U
  else Request.empty U

def expand (K : Finset (Fin P)) (t : Plan P R U) : Entry P R (steps U) :=
  fun z => (atName K t z.1.1 z.1.2).val z.2

def fill (K : Physical.Key a s) (hg : 0 < s → 2^a ≤ s*2^b)
    (t : Plan (perfect a).size (walks s b) U) :
    ↥(visible (perfect a) s b U K.val) := by
  let k := (perfect a).kept K.val
  let l := fun i => if i ∈ k then diff t.1 i else 0
  refine ⟨expand k t,?_⟩
  simp only [visible, mem_filter]
  constructor
  · apply sparse_member l
    · exact (sum_le_sum (fun i _ => by unfold l; split <;> simp)).trans (total t.1)
    · apply le_trans _ (kept_le K hg)
      exact card_le_card (by
        intro i hi
        by_contra he
        have h := (mem_filter.mp hi).2
        simp [l,k,he] at h)
    · intro i _
      exact (atName k t i.1 i.2).property
    · intro i hi z
      simp only [active,mem_filter,mem_univ,true_and,l] at hi
      by_cases he : i.1 ∈ k
      · rw [if_pos he] at hi
        simp [expand,atName,he,hi,Request.empty]
      · simp [expand,atName,he,Request.empty]
  · intro j hj
    have e : j.1.1 ∉ k := by simpa [k,viewSlots] using hj
    simp [expand,atName,e,Request.empty]

def index (c : Cuts P R) (u : active R (diff c)) :=
  place c u.val.1 u.val.2 (mem_filter.mp u.property).2

theorem index_inj (c : Cuts P R) : Function.Injective (index c) := by
  intro u v e
  obtain ⟨l,r⟩ := place_inj c (mem_filter.mp u.property).2 (mem_filter.mp v.property).2 e
  exact Subtype.ext (Prod.ext l r)

theorem onto (K : Physical.Key a s) (hg : 0 < s → 2^a ≤ s*2^b)
    (v : ↥(visible (perfect a) s b U K.val)) :
    ∃ t, fill K hg t = v := by
  have hr := v.property
  simp only [visible, mem_filter] at hr
  obtain ⟨hs,hv⟩ := hr
  letI : DecidableEq (Entry (perfect a).size (walks s b) (steps U)) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨l,hl,hr⟩ := mem_biUnion.mp hs
  obtain ⟨c,rfl⟩ := realize l (mem_sparseShapes.mp hl).1
  obtain ⟨g,_,eg⟩ := mem_image.mp hr
  let y := Function.extend (index c) g (fun _ => Request.empty U)
  refine ⟨(c,y),Subtype.ext (funext fun z => ?_)⟩
  change expand ((perfect a).kept K.val) (c,y) z = v.val z
  by_cases hk : z.1.1 ∈ (perfect a).kept K.val
  · rw [← eg]
    by_cases h : z.1.2.val < diff c z.1.1
    · have h' : z.1 ∈ active (walks s b) (diff c) := mem_filter.mpr ⟨mem_univ _,h⟩
      have hy : y (place c z.1.1 z.1.2 h) = g ⟨z.1,h'⟩ :=
        (index_inj c).extend_apply g (fun _ => Request.empty U) ⟨z.1,h'⟩
      simp [expand,atName,hk,h,hy,assemble,h']
    · simp [expand,atName,hk,h,assemble,active,Request.empty]
  · rw [hv z (by simp [viewSlots,hk])]
    simp [expand,atName,hk,Request.empty]

end
end IntervalSums.Machine.Physical.Walk
