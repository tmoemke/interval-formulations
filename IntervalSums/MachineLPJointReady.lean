/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleChart
public import IntervalSums.MachineSingleFlags
public import IntervalSums.MachineYieldBelow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Simultaneous reading of the four compressed records -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open Upper Upper.NamedKey Upper.NamedKey.GridFit

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option quotPrecheck false
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {seed : (i : ι) → PhysicalSeeds (p i).m (M i)}
    {G : (i : ι) → Bool × Bool → Site (n i) (p i).model.H (p i).m}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

theorem jointReady (hμ : ∀ i j, 0 ≤ (p i).μ j)
    {e : (i : ι) → Slice (M i) (TurnRead.Physical.heights (p i).P (p i).model (p i).μ
      (hμ i) false) (G i)}
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hs : PT R x (fun i => (physical (p i).m (M i)).code (seed i)))
    (hG : ∀ b : Bool × Bool, PT R x (fun i => Yield.site (G i b)))
    (he : ∀ b, PT R x (fun i => Yield.shortKey (e i b)))
    (hr : Yield.Room R (fun i => (p i).m) M true) :
    Single.Ready R x (label) (fun i => Literal.rationalJoint
      (TurnRead.Physical.heights (p i).P (p i).model (p i).μ (hμ i) false)
      (seed i) (G i) (e i) ((p i).d.coords (p i).ε (p i).qs false)
      ((p i).coords (hμ i) false)) := by
  unfold Literal.rationalJoint
  apply Ready.pairs
  · intro b
    have hg := hG b
    have hm := depth_pt 17 (inverse h)
    have chart : Coordinates R x (fun i => (p i).siteCoords false (G i b)) :=
      siteChart (G := fun i => G i b) (w := fun _ => false) h (PT.const h.input _) hg
    have hb := siteRoom hμ h (fun _ => false) (fun i => G i b)
    have hz := hg.right.right.right.left
    have hd := hg.right.right.left
    exact Yield.shortReady (t := fun i => (G i b).lo)
      (s := fun i => ((G i b).lo,(G i b).hi))
      (v := fun i => ((G i b).left,(G i b).right)) (d := fun i => (G i b).d)
      (seed := fun i => seed i (G i b).d) (e := fun i => e i b)
      (fun i => Incidence.siteHeader_eq _ _ _ _ ((p i).coords (hμ i) false) (G i b))
      (memory h) hz.left hg.left hm hM hd chart hz hg.right.right.right.right
      (Yield.atSeed (d := fun i => (G i b).d) hs hd) (he b) hr hb
  intro b
  apply ((hr.full.pow 6).mul (Bound.const R (2^12))).mono
  intro i
  rw [Raw.smallBelow_eq (hT := (p i).coords (hμ i) false _),← pow_mul,
    Nat.mul_comm _ 6,← pow_add]
  exact Raw.readerBelow_states ..

end
end IntervalSums.Machine.GramLP
