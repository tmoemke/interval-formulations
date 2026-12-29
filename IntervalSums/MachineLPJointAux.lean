/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPJointColumn
public import IntervalSums.MachineLPJointValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The complete tests for the compressed pair columns -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open Upper Upper.NamedKey Upper.NamedKey.GridFit
open Enumerate (Input)

set_option maxHeartbeats 200000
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

theorem pairAux (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hr : Yield.Room R (fun i => (p i).m) M true) :
    Auxiliary R x p (fun i j => (p i).codedSup (hμ i) (M i) (.inr (.inr (.inl j)))) := by
  have t := pairList_pt g hμ h hM hr
  refine ⟨_,_,fun i => (p i).pairCode_inj (hμ i) (M i),t,Family.intro t ?_⟩
  intro κ ix y j hy hj
  unfold Request.pairCode sigmaKey Machine.pairKey at hj
  let z := fun i => (j i).1
  let seed := fun i => (j i).2.1
  let τ := fun i => (j i).2.2.1
  let a := fun i => (j i).2.2.2.1
  let G := fun i => pairSites (p (ix i)).P (p (ix i)).model (z i) (τ i) (a i)
  let e := fun i => (j i).2.2.2.2
  have hp := hy.comp (h.pull ix)
  have hz : PT (R ∘ ix) y (fun i => (p (ix i)).address (z i)) := hj.left
  have ht : PT (R ∘ ix) y (fun i => Yield.named (τ i)) := hj.right.right.left
  have ha : PT (R ∘ ix) y (fun i => Yield.patterns.code (a i)) := hj.right.right.right.left
  have hs : PT (R ∘ ix) y (fun i => (physical (p (ix i)).m (M (ix i))).code (seed i)) :=
    hj.right.left
  have hN := hy.comp (hM.pull ix)
  have hG := pairSites_pt hz ht ha
  have he := hj.right.right.right.right
  unfold Request.fourKey at he
  have hh : (fun i => (p (ix i)).codedSup (hμ (ix i)) (M (ix i)) (.inr (.inr (.inl (j i))))) =
      fun i => (Literal.pairReader (Literal.cut (p (ix i)).F (z i) 1) ((p (ix i)).F.level (z i))
        (fun b => Literal.cut (p (ix i)).F (z i) (if b then 2 else 0))
        ((p (ix i)).atLevel false (z i)) (M (ix i)) (τ i)).both
          (Literal.rationalJoint ((p (ix i)).siteHeights (hμ (ix i)) false) (seed i)
            (G i) (e i) ((p (ix i)).d.coords (p (ix i)).ε (p (ix i)).qs false)
            ((p (ix i)).coords (hμ (ix i)) false)) :=
    funext fun i => (p (ix i)).rationalCompressed_eq (hμ (ix i)) (M (ix i)) (z i)
      (τ i) (seed i) (j i).2.2.2
  change Single.Ready (R ∘ ix) y (fun i => LPPT.tuple (p (ix i)).sk (p (ix i)).ak)
    (fun i => (p (ix i)).codedSup (hμ (ix i)) (M (ix i)) (.inr (.inr (.inl (j i)))))
  rw [hh]
  exact Single.Ready.both (pairReader_pt (fun i => hμ (ix i)) hp hN hz ht (hr.pull ix))
    (jointReady (G := G) (seed := seed) (e := e) (fun i => hμ (ix i)) hp hN hs hG
      (fun b => pairs_get b he) (hr.pull ix))

end
end IntervalSums.Machine.GramLP
