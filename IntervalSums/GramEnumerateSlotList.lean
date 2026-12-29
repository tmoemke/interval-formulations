/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateOrderKey
public import IntervalSums.GramEnumerateFrame
public import IntervalSums.GramEnumerateCoverage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ordered runtime lists for the exact slot alphabets
-/
namespace IntervalSums.Enumerate.Flat
open Anchor Anchor.Subdivision Anchor.Subdivision.Slice.Rational Comparison.Pivot.Band
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

instance (m D f : ℕ) : Flat (LeafName m D f) :=
  lift (fun v => (v.path,v.fine,v.first,v.n)) (by
    intro u v h
    exact LeafName.ext (congrArg Prod.fst h) (congrArg (fun z => z.2.1) h)
      (congrArg (fun z => z.2.2.1) h) (congrArg (fun z => z.2.2.2) h))

instance {α : Type} [Flat α] {m d : ℕ} {x : Search.Requests} (G : Cells α m d)
    (A : Cells.Admission x α) (K : Finset (Fin x.size)) : Flat (G.Descriptor A K) := by
  letI := keptFintype x K
  unfold Cells.Descriptor
  infer_instance

end IntervalSums.Enumerate.Flat

namespace IntervalSums.Signed.Gram
open Upper Upper.NamedKey Upper.NamedKey.GridFit Anchor.Subdivision
  Anchor.Subdivision.Slice.Rational.Record Enumerate

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M e : ℕ} {j : Fin (IntervalSums.Full.cap m)}

namespace SlotPlan
variable (p : SlotPlan n M j) (B : Allocation (m-j.val/2))

instance flat : Flat (p.Entry B) := by
  change Flat (Option (Slice.Row (m-j.val/2) (D M j.val) p.d p.f p.cell.real
    B.selected B.excess (U M j.val)))
  -- Only the retained pivot indices enter the key. Unfold the descriptor
  -- so the real cell data appear solely in its proof predicate.
  letI (K : Key (m-j.val/2)) := Slice.Rational.keptFintype (Comparison.Pivot.Band.perfect (m-j.val/2)) K
  unfold Slice.Row Comparison.Pivot.Band.Cells.Naming.Data Comparison.Pivot.Band.Cells.Descriptor
  infer_instance

def candidates : List (p.Entry B) :=
  letI := p.alphabet B
  Flat.elements _

theorem listed (x : p.Entry B) : x ∈ p.candidates B :=
  letI := p.alphabet B
  Flat.listed x

theorem nodup : (p.candidates B).Nodup :=
  letI := p.alphabet B
  Flat.nodup _

theorem length : (p.candidates B).length = Nat.card (p.Entry B) :=
  letI := p.alphabet B
  Flat.length _

theorem length_le : (p.candidates B).length ≤ 2^(3*B.envelope M j.val)+1 := by
  letI := (B.physical_bound M j.val p.header).1
  letI : Fintype (B.PhysicalRow M j.val p.header) :=
    Fintype.ofFinite _
  rw [length,Entry,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
  exact Nat.add_le_add_right ((physical_le p.cell B M j.val p.d p.f).trans
    (proposals_le B M j.val)) 1

end SlotPlan
end IntervalSums.Signed.Gram
