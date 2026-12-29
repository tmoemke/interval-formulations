/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineForestTrees
public import IntervalSums.MachineGramDecode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Bounding all intermediate tables of pruned trees -/
namespace IntervalSums.Machine.Physical.Forest
open Anchor Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096


def profile (N : ℕ) (t : Shape) :=
  vec (fun _ => ticks) (fun j : Fin N => t.level j.val)

def code (N : ℕ) (t : Shape) :=
  Frame.encode (ticks (size t)) (Frame.encode (ticks t.marks)
    (Frame.encode (profile N t) (table id t.paths)))

def state (N n : ℕ) := Frame.encode (ticks N)
  (Frame.encode (ticks n) (table (code N) (trees n)))

theorem height_le (t : Shape) : t.height ≤ t.nodes := by
  induction t <;> simp only [Shape.height,Shape.nodes] <;> omega

theorem profile_length {N : ℕ} (t : Shape) (h : size t ≤ N) (hp : t.Pruned) :
    (profile N t).length ≤ N*(2*N+1) := by
  apply (rows_bound _ N ?_).trans
  · simp
  intro u hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  simp only [ticks,List.length_replicate]
  exact (Shape.level_marks hp _).trans (by unfold size at h; omega)

theorem code_length {N : ℕ} (t : Shape) (h : size t ≤ N) (hp : t.Pruned) :
    (code N t).length ≤ 4*N+3+3*(N*(2*N+1)) := by
  have ht : (table id t.paths).length ≤ N*(2*N+1) := by
    apply (rows_bound _ N ?_).trans
    · simp only [List.length_map,Shape.paths_length]
      exact Nat.mul_le_mul_right _ (by unfold size at h; omega)
    intro u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    exact (path_length _ _ hj).trans (by unfold size at h; omega)
  have he := profile_length t h hp
  simp only [code,Frame.length_encode,ticks,List.length_replicate]
  unfold size at *
  omega

theorem short {ι : Type} {R N n : ι → ℕ} (h : Bound R N)
    (hb : Bound R (fun i => 2^N i)) (hn : ∀ i, n i ≤ N i) :
    Short R (fun i => state (N i) (n i)) := by
  have hc := ((h.scale 4).inc 3).add ((h.mul ((h.scale 2).inc 1)).scale 3)
  apply (((h.scale 4).inc 2).add (hb.mul ((hc.scale 2).inc 1))).mono
  intro i
  have ht := rows_bound ((trees (n i)).map (code (N i))) (4*N i+3+3*(N i*(2*N i+1))) (by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hs,hp⟩ := mem_trees.mp ht
    exact code_length t (hs.trans (hn i)) hp)
  rw [List.length_map] at ht
  have he := ht.trans (Nat.mul_le_mul_right _ ((trees_length (n i)).trans
    (Nat.pow_le_pow_right (by decide) (hn i))))
  simp only [state,Frame.length_encode,ticks,List.length_replicate,table]
  have := hn i
  omega

end
end IntervalSums.Machine.Physical.Forest
