/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBind
public import IntervalSums.MachineLPMainPT
public import IntervalSums.MachineYieldFinal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Generating every scalar reader from the rational input -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram TurnRead.Physical.Build.Closed
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]

variable [∀ i, DecidableEq (Z i)]

/-- Build all the auxiliary tests and the score tests on the input tape.
The branch bit and the parameters are themselves computed from this tape. -/
theorem readers (he : Evaluates p) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (hn : ∀ i, 2 ≤ n i) (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε)) :
    Readers R x p hμ := by
  apply bindReaders he hμ h hu
  · intro κ ix hs
    let a := fun i => p (ix i)
    letI : ∀ i, DecidableEq (a i).Tuple := fun _ => tupleEquality
    exact joinLocal (p := a) (fun i => hμ (ix i))
      (mainLocal_pt (p := a) (fun i => hn (ix i)) (h.pull ix) (hu.pull ix) hs)
      (supLocal (p := a) Yield.rows (fun i => hμ (ix i)) (fun i => hn (ix i))
        (h.pull ix) (hu.pull ix) hs)
  · intro κ ix hs
    let a := fun i => p (ix i)
    letI : ∀ i, DecidableEq (a i).Tuple := fun _ => tupleEquality
    exact joinCoded (p := a) (fun i => hμ (ix i))
      (mainCoded_pt (p := a) (fun i => hn (ix i)) (h.pull ix) (hu.pull ix) hs)
      (supCoded (p := a) Yield.rows (fun i => hμ (ix i)) (fun i => hn (ix i))
        (h.pull ix) (hu.pull ix) hs)
end
end IntervalSums.Machine.GramLP
