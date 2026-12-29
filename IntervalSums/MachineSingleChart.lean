/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldSupplement
public import IntervalSums.MachineSingleSeed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The width of the physical record at a site -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open Comparison.Pivot.Band Yield
open Enumerate (Input)

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
noncomputable section

namespace Request
section
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
    (hμ : ∀ j, 0 ≤ p.μ j) (w : Bool) (M : ℕ)

abbrev siteHeights (w : Bool) := TurnRead.Physical.heights p.P p.model p.μ hμ w

abbrev siteCoords (w : Bool) (G : Site n p.model.H p.m) :=
  p.d.coords p.ε p.qs w G.h.val

abbrev siteSeed (M : ℕ) (G : Site n p.model.H p.m) := seeds (Upper.U M G.d.val) (pos_U _ _)
end
end Request

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] {w : ι → Bool}
    {G : (i : ι) → Site (n i) (p i).model.H (p i).m}

theorem siteChart (h : PT R x (fun i => (p i).input))
    (hw : PT R x (fun i => [w i])) (hg : PT R x (fun i => site (G i))) :
    Coordinates R x (fun i => (p i).siteCoords (w i) (G i)) := by
  intro κ ix y j hy hj
  exact coordinate (hy.comp (h.pull ix)) (hy.comp (hw.pull ix))
    (hy.comp (hg.left.countNat.pull ix)) hj.countNat

theorem siteRoom (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (w : ι → Bool)
    (G : (i : ι) → Site (n i) (p i).model.H (p i).m) :
    Bound R (fun i => 2^(Literal.depth ((p i).siteCoords (w i) (G i))
      ((G i).lo,(G i).hi) ((G i).left,(G i).right)+1)) :=
  depth_bound (h := fun i => (G i).h.val)
    (fun i => (p i).siteHeights (hμ i) (w i))
    (fun i => (p i).coords (hμ i) (w i) _)
    (fun i => (p i).hn) (ScalarRaw.length (base_pt h)).count_bound

end
end IntervalSums.Machine.GramLP
