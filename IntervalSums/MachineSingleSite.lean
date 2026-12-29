/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleSiteOrder
public import IntervalSums.MachineYieldBelow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling site indicators with their seed-dependent records -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open Comparison.Pivot.Band Yield
open Enumerate (Input)

set_option maxHeartbeats 190000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
noncomputable section
open TurnRead.Physical.Build

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] {w : ι → Bool}
    {G : (i : ι) → Site (n i) (p i).model.H (p i).m}

theorem siteLocal (g : Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hw : PT R x (fun i => [w i])) (hr : Room R (fun i => (p i).m) M false) :
    Auxiliary R x p (fun i j => (p i).localSup (hμ i) (w i) (M i) (.inr (.inl j))) := by
  have t := siteLocal_pt g hμ h hM hw hr
  refine ⟨_,_,fun i => (p i).indexLocal_inj (hμ i) (w i) (M i),t,Family.intro t ?_⟩
  intro κ ix y j hy hj
  let G := fun i => (j i).1
  have hp := hy.comp (h.pull ix)
  have hm := depth_pt 17 (inverse hp)
  have hg : PT (R ∘ ix) y (fun i => site (G i)) := hj.left
  have chart : Coordinates (R ∘ ix) y (fun i => (p (ix i)).siteCoords (w (ix i)) (G i)) :=
     siteChart (G := G) hp (hy.comp (hw.pull ix)) hg
  have hb := siteRoom (fun i => hμ (ix i)) hp (w ∘ ix) G
  have hs := hg.right.right.right.left
  have hv := hg.right.right.right.right
  simp only [Request.localSup,localExtra,Incidence.rationalSite]
  refine Prepared.tensor (siteReader (G := G) (planHeight hp) hm hg) ?_
  exact rawReady (t := fun i => (G i).lo) (s := fun i => ((G i).lo,(G i).hi))
    (v := fun i => ((G i).left,(G i).right)) (d := fun i => (G i).d)
    (seed := fun i => (j i).2.1) (e := fun i => (j i).2.2)
    (fun _ => rfl) (fun i => Incidence.siteHeader_eq _ _ _ _
      ((p (ix i)).coords (hμ (ix i)) (w (ix i))) (G i))
    (memory_pt hm) hs.left hg.left hm (hy.comp (hM.pull ix)) hg.right.right.left chart
    hs hv hj.right.left hj.right.right (hr.pull ix) hb

theorem siteCoded (g : Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hr : Room R (fun i => (p i).m) M true) :
    Auxiliary R x p (fun i j => (p i).codedSup (hμ i) (M i) (.inl j)) := by
  have t := siteCoded_pt g hμ h hM hr
  refine ⟨_,_,fun i => (p i).indexCoded_inj (hμ i) (M i),t,Family.intro t ?_⟩
  intro κ ix y j hy hj
  let G := fun i => (j i).1
  have hp := hy.comp (h.pull ix)
  have hm := depth_pt 17 (inverse hp)
  have hg : PT (R ∘ ix) y (fun i => site (G i)) := hj.left
  have chart : Coordinates (R ∘ ix) y (fun i => (p (ix i)).siteCoords false (G i)) :=
     siteChart (G := G) hp (w := fun _ => false) (PT.const hy.input _) hg
  have hb := siteRoom (fun i => hμ (ix i)) hp (fun _ => false) G
  have hs := hg.right.right.right.left
  have hv := hg.right.right.right.right
  simp only [Request.codedSup,codedExtra,Incidence.smallSite]
  refine Prepared.tensor (siteReader (G := G) (planHeight hp) hm hg) ?_
  exact shortReady (t := fun i => (G i).lo) (s := fun i => ((G i).lo,(G i).hi))
    (v := fun i => ((G i).left,(G i).right)) (d := fun i => (G i).d)
    (seed := fun i => (j i).2.1) (e := fun i => (j i).2.2)
    (fun i => Incidence.siteHeader_eq _ _ _ _
      ((p (ix i)).coords (hμ (ix i)) false) (G i))
    (memory_pt hm) hs.left hg.left hm (hy.comp (hM.pull ix)) hg.right.right.left chart
    hs hv hj.right.left hj.right.right (hr.pull ix) hb

end
end IntervalSums.Machine.GramLP
