/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalKey
public import IntervalSums.MachineGramSources

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Generating bounded pruned trees without recursive parsing -/
namespace IntervalSums.Machine.Physical.Forest
open Anchor Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096


def size (t : Shape) := 3 * t.nodes + t.marks + 2

def trees : ℕ → List Shape
  | 0 => []
  | n+1 =>
      (((List.range (n+1)).map Shape.leaf).filter (fun t => decide (size t ≤ n+1))) ++
      ((((trees n).product (trees n)).map (fun p => Shape.fork p.1 p.2)).filter
        (fun t => decide (size t ≤ n+1 ∧ 0 < t.marks)))

theorem mem_trees {t : Shape} {n : ℕ} : t ∈ trees n ↔ size t ≤ n ∧ t.Pruned := by
  induction n generalizing t with
  | zero => simp [trees,size]
  | succ n ih =>
    cases t with
    | leaf k =>
      simp [trees,size,Shape.marks,Shape.nodes,Shape.Pruned]
      omega
    | fork l r =>
      simp [trees,ih,size,Shape.marks,Shape.nodes,Shape.Pruned]
      grind

theorem trees_nodup (n : ℕ) : (trees n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [trees,List.nodup_append]
    refine ⟨List.Nodup.filter _ (List.nodup_range.map (by intro i j h; exact Shape.leaf.inj h)),
      List.Nodup.filter _ ((ih.product ih).map ?_),?_⟩
    · rintro ⟨l,r⟩ ⟨u,v⟩ h
      exact Prod.ext (Shape.fork.inj h).1 (Shape.fork.inj h).2
    · intro a ha b hb he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hb).1
      contradiction

def pad (n : ℕ) (t : Shape) := t.emit (List.replicate (n-size t) false)

theorem trees_length (n : ℕ) : (trees n).length ≤ 2^n := by
  let l := ((Listing.bits.power n).values.entries).map List.ofFn
  have hn := (trees_nodup n).map (f := pad n) (fun _ _ h => (Shape.unique h).1)
  have he : (trees n).map (pad n) ⊆ l := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    have hh := (mem_trees.mp ht).1
    have hl : (pad n t).length = n := by
      rw [pad,Shape.size,List.length_replicate]
      unfold size at *
      omega
    let v := fun j : Fin n => (pad n t)[j.val]'(by rw [hl]; exact j.isLt)
    refine List.mem_map.mpr ⟨v,(Listing.bits.power n).values.listed v,?_⟩
    apply List.ext_getElem
    · simp [hl]
    intro i hi hj
    rw [List.getElem_ofFn]
  have h := List.Subperm.length_le (List.subperm_of_subset hn he)
  simpa [l,Enumeration.length,Fintype.card_fun] using h

theorem path_length (t : Shape) (p : List Bool) (hp : p ∈ t.paths) :
    p.length ≤ t.nodes := by
  induction t generalizing p with
  | leaf n =>
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hp
    simp
  | fork l r hl hr =>
    rw [Shape.paths,List.mem_append] at hp
    rcases hp with h|h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      simp only [List.length_cons,Shape.nodes]
      have := hl p hp
      omega
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      simp only [List.length_cons,Shape.nodes]
      have := hr p hp
      omega

end
end IntervalSums.Machine.Physical.Forest
