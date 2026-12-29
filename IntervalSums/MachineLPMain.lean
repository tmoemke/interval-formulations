/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPMainFull
public import IntervalSums.MachineLPMainCoded

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The compressed main column tests -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper Upper.Uniform
open TurnRead.Physical.Build.Closed Single
open Enumerate (Input)
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {w : ι → Bool}

theorem physicalGate_pt {v : (i : ι) → (p i).Tuple}
    {W : (i : ι) → Skeleton (n i) (p i).m 16}
    {s : (i : ι) → ShortHeader.SeedAt (n i) (p i).m}
    {e : (i : ι) → Replies (n i) (p i).m}
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hv : PT R x (fun i => (p i).symbol (v i)))
    (hw : PT R x (fun i => (skeletons (n i) (p i).m).code (W i)))
    (hs : PT R x (fun i => (scripts (n i) (p i).m).code (s i,e i))) :
    Ready R x (fun i => (p i).symbol) (fun i => (p i).physicalGate (v i) (W i) (s i) (e i)) := by
  simp only [Request.physicalGate,inputCodedGate,Position.compressedInput_eq]
  exact Gate.coded_pt (ScalarRaw.length (base_pt h)) (height h) (depth_pt 17 (inverse h))
    (codedOrder h) hv hw hs.left hs.right
    (Gate.Coords.fromRequest h (w := fun _ => false) (PT.const h.input _))
    (hu.mono (fun _ => Nat.pow_le_pow_left (Nat.le_add_left _ _) _))

variable [∀ i, DecidableEq (p i).Tuple]

theorem mainCoded (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = false) (hf : Nonempty (PhysicalFrames R x p)) :
    Auxiliary R x p (fun i => codedMain (p i).physicalPlan (p i).physicalGate) := by
  obtain ⟨b⟩ := hf
  have t := b.table_pt hn h hu hs
  refine ⟨b.order,b.keys,b.keys_inj,t,Family.intro (qs := b.order) t ?_⟩
  intro κ ix y j hy hj
  have hp := hy.comp (h.pull ix)
  unfold PhysicalFrames.keys PhysicalFrames.inner sigmaKey at hj
  have a := Prepared.occurrences hj.right.left (fun i => (p (ix i)).symbol_inj)
  have g := physicalGate_pt (p := fun i => p (ix i)) hp (hu.pull ix)
    hj.right.left hj.right.right.left hj.left
  have f := b.read ix y (fun i => (j i).2.2.1) (fun i => (j i).2.2.2.1)
    (fun i => (j i).2.2.2.2) hy hj.right.left hj.right.right.left hj.right.right.right
  exact Prepared.tensor a (Prepared.tensor g f)

end
end IntervalSums.Machine.GramLP
