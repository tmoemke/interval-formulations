/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalarRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar parameters, query cache and local prices

The height is available for iteration without treating an arbitrary
binary integer as a short loop. Its unary encoding is assembled from
the lengths of the scale list and the binary cap and horizon.
-/

namespace IntervalSums.Machine.ScalarRaw
open Words.Dimensions

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}

theorem queries (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ScalePT.queries (p i).d (p i).key (p i).qs) :=
  (scores h).left

theorem addresses (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ScalePT.addresses (p i).d (p i).key (p i).w (p i).zs) :=
  (scores h).right.left

theorem codes (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (p i).code (p i).zs.data) :=
  (scores h).right.right

theorem scales (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ScalePT.encode (p i).cache) :=
  PT.dataTable (fun i => (p i).d) (fun i => (p i).qs) (horizon h) (accuracy h)
    (queries h).namedScales

theorem height (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (p i).cache.height) := by
  have t := scales h
  exact tick_add (horizon h).tickClog (tick_mul t.scaleEntries.size t.scaleCap.ceilRat.tickClog)

theorem depth (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (Enumerate.depth (p i).ε)) :=
  (accuracy h).scalarDepthTicks

theorem digits (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (Enumerate.bits (p i).ε)) :=
  (accuracy h).scalarBitTicks

theorem delta (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ratField ((p i).ε/2/8)) :=
  (accuracy h).scalarDelta

theorem prices [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ScalePT.prices (p i).fees (p i).zs) :=
  PT.preparePrices (fun i => (p i).hn) (fun i => (p i).he) (fun i => (p i).h1)
    (fun i => (p i).key_inj) (scales h) (queries h) (addresses h)

end IntervalSums.Machine.ScalarRaw
