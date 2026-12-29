/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPMainTables

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The ordinary main column tests -/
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

theorem height (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (p i).model.H) :=
  exactHeight h (fun i => (p i).d.matches (p i).ε (p i).qs (p i).hn (p i).he (p i).h1)

theorem localGate_pt {v : (i : ι) → (p i).Tuple}
    {W : (i : ι) → FullKey (n i) (p i).m (p i).directOrder 16}
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hv : PT R x (fun i => (p i).symbol (v i)))
    (hw : PT R x (fun i => (headers (n i) (p i).m (p i).directOrder).code (W i))) :
    Ready R x (fun i => (p i).symbol) (fun i => (p i).localGate (v i) (W i)) := by
  simp only [Request.localGate,inputFullGate,Position.ordinaryInput_eq]
  exact Gate.local_pt (ScalarRaw.length (base_pt h)) (height h) (depth_pt 17 (inverse h))
    (localOrder h) hv hw (Gate.Coords.fromRequest h (GramLP.useMass h))
    (hu.mono (fun _ => Nat.pow_le_pow_left (Nat.le_add_left _ _) _))

variable [∀ i, DecidableEq (p i).Tuple]

theorem mainLocal (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = true) (hf : Nonempty (LocalFrames R x p)) :
    Auxiliary R x p (fun i => fullMain (p i).localPlan (p i).localGate) := by
  obtain ⟨b⟩ := hf
  have t := b.table_pt hn h hu hs
  refine ⟨b.order,b.keys,b.keys_inj,t,Family.intro (qs := b.order) t ?_⟩
  intro κ ix y j hy hj
  have hp := hy.comp (h.pull ix)
  unfold LocalFrames.keys sigmaKey at hj
  have a := Prepared.occurrences hj.left (fun i => (p (ix i)).symbol_inj)
  have g := localGate_pt (p := fun i => p (ix i)) hp (hu.pull ix) hj.left hj.right.left
  have sw := Gate.skeleton_pt (depth_pt 17 (inverse hp)) hj.right.left
  have f := b.read ix y (fun i => (j i).1) (fun i => skeleton (j i).2.1)
    (fun i => (j i).2.2) hy hj.left sw hj.right.right
  exact Prepared.tensor a (Prepared.tensor g f)

end
end IntervalSums.Machine.GramLP
