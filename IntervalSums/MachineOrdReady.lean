/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdExtra
public import IntervalSums.MachineScaleRules
public import IntervalSums.RationalDP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar legality from the original tape

The executable grammar substitutes the rational price for the
mathematical price. This changes neither the local tests nor the
root test.
-/
namespace IntervalSums.Machine.ScalarRaw

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, Fintype (Z i)]

theorem checks (h : PT R x (fun i => (p i).input)) :
    OrdPT.Checks R x (fun i => Protocol.rules (p i).P
      ((p i).d.prepared (p i).ε (p i).qs (p i).hn (p i).he (p i).h1).L
      (fun z => (p i).w z) (Enumerate.depth (p i).ε)) :=
  PT.rules (prices h) (length h) (depth h)

theorem localChecks (h : PT R x (fun i => (p i).input)) :
    OrdPT.Checks R x (fun i => Enumerate.localRules (p i).P
      ((p i).d.prepared (p i).ε (p i).qs (p i).hn (p i).he (p i).h1).L
      (fun z => (p i).w z) (Enumerate.depth (p i).ε)
      ((p i).fees.field (Enumerate.depth (p i).ε))) where
  root := (checks h).root
  leaf := (checks h).leaf
  node := (checks h).node

end IntervalSums.Machine.ScalarRaw
