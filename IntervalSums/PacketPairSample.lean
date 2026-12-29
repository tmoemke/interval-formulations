/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRiskGroup
public import IntervalSums.PacketVerifierPair
public import IntervalSums.PacketMarkData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted comparison error on occurrences of pairs of rank blocks

The occurrence measure is not normalized. Restricting to a fixed height,
orientation and distance can leave it empty or with mass greater than one.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  Comparison.Pivot.Band Anchor.Subdivision.Witness RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

structure PairSample (m M : ℕ) where
  src : Marks.Block
  dst : Marks.Block
  seed : PhysicalSeeds m M

namespace PairSample

variable {n H m M : ℕ} {I : Type} [Fintype I] (D : Heights n I H)
  (h : ℕ) (d : Fin (Full.cap m)) (dir : Option Bool)
  (α : I → ℝ) (x : PairSample m M)

def origin := D.pairOrigin h x.src x.dst d x.seed
def search := D.pairPolicy h x.src x.dst d M α dir

def loss := (x.origin D h d).risk (x.search D h d dir α)
def budget := Grid.total (x.search D h d dir α).α

def mark (i : Fin (perfect (m-d.val/2)).size) : MarkData M d :=
  (some (Cuts.blockCells D.weighted h x.src x.dst (D.T h) d M),
    (x.origin D h d).actualName i, x.src.mark (2^(m-d.val/2))
      ((perfect (m-d.val/2)).orderAt 0 i + 1))

def Fresh (L : Law (PairSample m M)) :=
  ∀ i (F : MarkData M d → PhysicalSeeds m M → ℝ),
    L.avg (fun z => F (z.mark D h d i) z.seed) =
    L.avg (fun z => (Law.uniform _).avg (F (z.mark D h d i)))

set_option maxHeartbeats 850000 in
theorem charge (L : Law (PairSample m M)) (hf : Fresh D h d L) :
    L.avg (loss D h d dir α) ≤ 2 * L.avg (budget D h d dir α) := by
  let A (j : L.Ω) := (L.draw j).origin D h d
  let p := D.policy h α dir
  let cells (j : L.Ω) := some (Cuts.blockCells D.weighted h (L.draw j).src (L.draw j).dst (D.T h) d M)
  let f (j : L.Ω) (i : Fin (perfect (m-d.val/2)).size) :=
    (L.draw j).src.mark (2^(m-d.val/2)) ((perfect (m-d.val/2)).orderAt 0 i + 1)
  have hm (i : Fin (perfect (m-d.val/2)).size)
      (F : Option (Anchor.Cell × Anchor.Cell) → ℕ → Origin.MarkName M d → PhysicalSeeds m M → ℝ) :
      (∑ j, L.weight j * F (cells j) (f j i) ((A j).actualName i) (L.draw j).seed) =
      ∑ j, L.weight j * (Law.uniform _).avg (F (cells j) (f j i) ((A j).actualName i)) :=
    hf i (fun z => F z.1 z.2.2 z.2.1)
  have hc := Origin.grouped_charge d A p cells L.weight (fun j => (L.draw j).seed)
    f (fun _ => D.T h) L.nonneg (fun _ => digits M d.val) (fun _ => rfl) (fun _ _ => rfl) hm
  change (∑ j, L.weight j * Origin.risk (A j) (p (cells j))) ≤ _ at hc
  exact hc

end PairSample
end
end IntervalSums.TurnRead.Physical
