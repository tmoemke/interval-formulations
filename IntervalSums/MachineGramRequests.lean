/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramDecode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The list of distinct comparison requests

The temporary alphabet consists of all answer and mask patterns.
Its size is polynomial in the unary comparison parameter. The image
is taken before any powers for slots and locations are formed.
-/
namespace IntervalSums.Machine.Probes
open Catalog Comparison GramLP Listing Upper.Uniform
open scoped Classical
noncomputable section
set_option exponentiation.threshold 8192

def realize (U : ℕ) (v : Code (steps U)) : Upper.Uniform.Request U :=
  ⟨decode (Nat.clog 2 U) v,by
    simp only [Comparison.requests, Finset.mem_image]
    exact ⟨v,Finset.mem_univ _,rfl⟩⟩

def distinct (U : ℕ) := ((patterns (steps U)).values.entries.map (realize U)).dedup

theorem distinct_complete (U : ℕ) (r : Upper.Uniform.Request U) : r ∈ distinct U := by
  have hr := r.property
  simp only [Comparison.requests, Finset.mem_image] at hr
  obtain ⟨v,_,hv⟩ := hr
  exact List.mem_dedup.mpr (List.mem_map.mpr
    ⟨v,(patterns (steps U)).values.listed v,Subtype.ext hv⟩)

def requests (U : ℕ) : Listing (Upper.Uniform.Request U) where
  values := ⟨distinct U, (distinct U).length, List.nodup_dedup _,distinct_complete U⟩
  code := request
  inj := request_inj
  pos := by
    obtain ⟨a,_⟩ := List.length_pos_iff_exists_mem.mp (patterns (steps U)).pos
    exact List.length_pos_of_mem (distinct_complete U (realize U a))

def scripts (U r : ℕ) : Listing (Script U r) :=
  (requests U).power (Nat.clog 2 (r+1))

variable {ι : Type} {R U r : ι → ℕ} {x : ι → Machine.Tape}

theorem patterns_pt (hu : ∀ i, 1 < U i) (h : PT R x (fun i => ticks (U i))) :
    PT R x (fun i => (patterns (steps (U i))).tape) := by
  apply genPatterns (fun i => Nat.mul_pos (Nat.succ_pos _) (Nat.clog_pos (by decide) (hu i)))
    (steps_pt h.countNat)
  refine (((h.count_bound.scale 2).pow 4608).scale (2^11)).mono ?_
  intro i
  rw [Listing.count_eq]
  exact (Comparison.enumeration (hu i)).1

theorem requests_pt (hu : ∀ i, 1 < U i) (h : PT R x (fun i => ticks (U i))) :
    PT R x (fun i => (requests (U i)).tape) := by
  have g := patterns_pt hu h
  unfold Listing.tape at g
  let l := fun i => (patterns (steps (U i))).values.entries
  let ix := fun j : StepIndex l => j.1
  have hb : Bound R (fun i => 2^Nat.clog 2 (U i)) :=
    (h.count_bound.scale 2).mono (fun i => Comparison.height_bound (hu i))
  have z := g.localInput
  have e := decode_pt (a := record l) (z.right.comp (h.countNat.tickClog.pull ix)) (hb.pull ix) z.left
  have f := g.mapRows (B := fun i => Upper.Uniform.Request (U i)) (f := fun _ => request)
    (fun i => realize (U i)) e
  exact f.dedupRows (fun _ => request_inj)

theorem genScripts (hu : ∀ i, 1 < U i) (hr : ∀ i, 0 < r i)
    (h : PT R x (fun i => ticks (U i))) (g : PT R x (fun i => field (r i))) :
    Generates R x (fun i => scripts (U i) (r i)) := by
  have t := (g.addNat (b := fun _ => 1) (PT.const h.input _)).tickClog
  have v : Generates R x (fun i => requests (U i)) := fun _ => requests_pt hu h
  exact v.power t (fun i => Nat.clog_pos (by decide) (by have := hr i; omega))

end
end IntervalSums.Machine.Probes
