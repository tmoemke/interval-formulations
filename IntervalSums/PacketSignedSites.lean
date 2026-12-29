/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedAddress
public import IntervalSums.PacketPolicyOpposite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Grouping the truthful sources by their physical endpoints

The distance, orientation and four endpoints determine the header,
the policy, and the set of addresses served by an occurrence. Ranks
inside the blocks may vary across the signed representation.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]


@[ext] structure Site (n H m : ℕ) where
  h : Fin (H+1)
  dir : Option Bool
  d : Fin (Full.cap m)
  lo : Fin (n+1)
  hi : Fin (n+1)
  left : Fin (n+1)
  right : Fin (n+1)
  deriving Fintype

namespace Site
variable (G : Site n H m) (R : RankData n H) (D : Heights n I H)

def src := R.index G.h.val G.lo
def dst := R.index G.h.val G.left

def Realized :=
  let B := R.block G.h.val (G.src R)
  let C := R.block G.h.val (G.dst R)
  B.lo = G.lo.val ∧ B.hi = G.hi.val ∧ C.lo = G.left.val ∧ C.hi = G.right.val ∧
  match G.dir with
  | none => G.d = PatternRoles.singleton m ∧ G.src R = G.dst R
  | some b =>
      0 < G.d.val ∧ G.d.val/2 < m ∧
      (if b then G.dst R + 1 = G.src R else G.src R + 1 = G.dst R) ∧
      G.d = PatternRoles.lookup H m G.h.val (Turns.memory _ (G.dst R)) b

def span :=
  max (D.T G.h.val (G.hi.val+1) - D.T G.h.val G.lo.val)
      (D.T G.h.val (G.right.val+1) - D.T G.h.val G.left.val)

def view (M : ℕ) :=
  ShortHeader.absolute M (G.d,0,0) (D.T G.h.val G.lo.val)
    (D.T G.h.val (G.hi.val+1)) (G.span D)

def cells (M : ℕ) := ((G.view D M).first,(G.view D M).last)
def policy (M : ℕ) (α : I → ℝ) :=
  D.policy G.h.val α G.dir (some (G.cells D M))

def budget (M : ℕ) (α : I → ℝ) :=
  if G.Realized R then Grid.total (G.policy D M α).α / (2:ℝ)^(m-G.d.val/2) else 0

theorem cells_eq (M : ℕ) (hr : G.Realized R) :
    G.cells D M = Cuts.blockCells false G.h.val (R.block G.h.val (G.src R))
      (R.block G.h.val (G.dst R)) (D.T G.h.val) G.d M := by
  obtain ⟨hl,hh,hl',hh',_⟩ := hr
  unfold Cuts.blockCells
  rw [hl,hh,hl',hh']
  rfl

theorem view_eq (M : ℕ) (hr : G.Realized R) :
    G.view D M = D.rawView G.h.val (R.block G.h.val (G.src R))
      (R.block G.h.val (G.dst R)) G.d M := by
  obtain ⟨hl,hh,hl',hh',_⟩ := hr
  unfold Heights.rawView Heights.rawSpan
  rw [hl,hh,hl',hh']
  rfl

end Site
end
end IntervalSums.TurnRead.Physical.Direct
