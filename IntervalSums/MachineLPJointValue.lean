/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPJointReady
public import IntervalSums.MachineYieldReader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Removing a transport from the four-record test -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open Upper Upper.NamedKey Upper.NamedKey.GridFit
open Enumerate (Input)

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option quotPrecheck false
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {τ : (i : ι) → PairTag (n i) (p i).model.H (p i).m}
    {seed : (i : ι) → PhysicalSeeds (p i).m (M i)} {a : ι → Bool → Option Bool}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

namespace Request
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
    (hμ : ∀ j, 0 ≤ p.μ j) (M : ℕ) (z : Z) (τ : PairTag n p.model.H p.m)
    (s : PhysicalSeeds p.m M)

theorem joint_change {G H : Bool × Bool → Site n p.model.H p.m} (eq : G = H)
    (e : Slice M (p.siteHeights hμ false) H) :
    (Literal.rationalJoint (p.siteHeights hμ false) s G (eq.symm ▸ e) (p.d.coords p.ε p.qs false)
      (p.coords hμ false) : Test p.Tuple) =
    Literal.rationalJoint (p.siteHeights hμ false) s H e (p.d.coords p.ε p.qs false)
      (p.coords hμ false) := by
  subst G
  rfl

theorem rationalCompressed_eq (e : PairSlice M p.P p.model p.μ hμ z τ) :
    (Literal.rationalCompressed p.P p.model p.μ hμ z s τ e p.F (p.d.coords p.ε p.qs false)
      (p.coords hμ false) : Test p.Tuple) =
    (Literal.pairReader (Literal.cut p.F z 1) (p.F.level z)
      (fun b => Literal.cut p.F z (if b then 2 else 0)) (p.atLevel false z) M τ).both
      (Literal.rationalJoint (p.siteHeights hμ false) s (pairSites p.P p.model z τ e.1) e.2
        (p.d.coords p.ε p.qs false) (p.coords hμ false)) :=
  congrArg (Test.both _) (p.joint_change hμ M s (Literal.sitesAt_eq p.P p.model z τ p.F e.1) e.2)

end Request

theorem pairReader_pt (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hz : PT R x (fun i => (p i).address (z i)))
    (ht : PT R x (fun i => Yield.named (τ i)))
    (hr : Yield.Room R (fun i => (p i).m) M true) :
    Single.Ready R x (label) (fun i => Literal.pairReader (Literal.cut (p i).F (z i) 1)
      ((p i).F.level (z i)) (fun b => Literal.cut (p i).F (z i) (if b then 2 else 0))
      ((p i).atLevel false (z i)) (M i) (τ i)) := by
  have hn := ScalarRaw.length (base_pt h)
  have hc := addressCut 1 hn hz
  have hh := addressLevel hz
  have hm := depth_pt 17 (inverse h)
  have hH := planHeight h
  have g := indicator (w := fun _ => false) (τ := fun i => (τ i).1) hμ h hz
    (PT.const h.input _) hM.countNat ht.left hr.full
  exact g.both ((Yield.options_pt hn hH hm hc hh ht).both (Yield.checkBuckets hH hm hc hh ht))

end
end IntervalSums.Machine.GramLP
