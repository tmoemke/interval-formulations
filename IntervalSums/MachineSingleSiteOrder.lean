/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleChart
public import IntervalSums.MachineYieldOrders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating the local and compressed site columns -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open Comparison.Pivot.Band Yield
open Enumerate (Input)

set_option maxHeartbeats 190000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
noncomputable section

theorem siteProducts {ι : Type} {R : ι → ℕ} {x : ι → Tape} {A B : ι → Type}
    {a : (i : ι) → Input (A i)} {b : (i : ι) → Input (B i)}
    {e : (i : ι) → A i → Tape} {f : (i : ι) → B i → Tape}
    (h : PT R x (fun i => table (e i) (a i).data))
    (g : PT R x (fun i => table (f i) (b i).data)) :
    PT R x (fun i => table (pairKey (e i) (f i)) (prodOrder (a i) (b i)).data) :=
  h.depProduct g

namespace Request
section
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
    (hμ : ∀ j, 0 ≤ p.μ j) (w : Bool) (M : ℕ)

abbrev colsLocal (w : Bool) (M : ℕ) :=
  SiteColumns p.m M (p.siteHeights hμ w)

def indexLocal (w : Bool) (M : ℕ) : p.colsLocal hμ w M → Tape :=
  sigmaKey site fun G => pairKey (p.siteSeed M G).code rawKey

theorem indexLocal_inj (w : Bool) (M : ℕ) :
    Function.Injective (p.indexLocal hμ w M) :=
  sigma_inj site_inj fun G => Catalog.pair_inj (p.siteSeed M G).inj rawKey_inj

def orderLocal (w : Bool) (M : ℕ) (g : Rows) : Input (p.colsLocal hμ w M) :=
  sigmaOrder (sites n p.model.H p.m).input fun G =>
    prodOrder (p.siteSeed M G).input
      (g.rawOrder (T := p.siteCoords w G) (s := (G.lo,G.hi)) (v := (G.left,G.right))
        (d := G.d) (M := M) rfl
        (Incidence.siteHeader_eq _ M _ _ (p.coords hμ w) G))

abbrev colsCoded (M : ℕ) :=
  SmallSites p.m M (p.siteHeights hμ false)

def indexCoded (M : ℕ) : p.colsCoded hμ M → Tape :=
  sigmaKey site fun G => pairKey (p.siteSeed M G).code shortKey

theorem indexCoded_inj (M : ℕ) :
    Function.Injective (p.indexCoded hμ M) :=
  sigma_inj site_inj fun G => Catalog.pair_inj (p.siteSeed M G).inj shortKey_inj

def orderCoded (M : ℕ) (g : Rows) : Input (p.colsCoded hμ M) :=
  sigmaOrder (sites n p.model.H p.m).input fun G =>
    prodOrder (p.siteSeed M G).input
      (g.shortOrder (T := p.siteCoords false G) (s := (G.lo,G.hi)) (v := (G.left,G.right))
        (d := G.d) (M := M)
        (Incidence.siteHeader_eq _ M _ _ (p.coords hμ false) G))
end
end Request

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] {w : ι → Bool}
    {G : (i : ι) → Site (n i) (p i).model.H (p i).m}

theorem siteLocal_pt (g : Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hw : PT R x (fun i => [w i])) (hr : Room R (fun i => (p i).m) M false) :
    PT R x (fun i => table ((p i).indexLocal (hμ i) (w i) (M i))
      ((p i).orderLocal (hμ i) (w i) (M i) g).data) := by
  have hn := ScalarRaw.length (base_pt h)
  have hm := depth_pt 17 (inverse h)
  have hH := planHeight h
  unfold Request.indexLocal Request.orderLocal
  apply PT.sigmaNames (sites_pt hn hH hm)
  intro κ ix G y hy hg
  have h' := hy.comp (h.pull ix)
  have m' := hy.comp (hm.pull ix)
  have M' := hy.comp (hM.pull ix)
  have chart : Coordinates (R ∘ ix) y (fun i => (p (ix i)).siteCoords (w (ix i)) (G i)) :=
     siteChart (G := G) h' (hy.comp (hw.pull ix)) hg
  have hb := siteRoom (fun i => hμ (ix i)) h' (w ∘ ix) G
  have hd := hg.right.right.left
  have seed := (hr.pull ix).genSeed (d := fun i => (G i).d) m' M' hd
  have rows := g.raw_pt (s := fun i => ((G i).lo,(G i).hi)) (v := fun i => ((G i).left,(G i).right))
      (T := fun i => (p (ix i)).siteCoords (w (ix i)) (G i)) (M := M ∘ ix)
      (H₀ := fun i => (G i).Header ((p (ix i)).siteHeights (hμ (ix i)) (w (ix i))) (M (ix i)))
      (d := fun i => (G i).d) (fun _ => rfl)
      (fun i => Incidence.siteHeader_eq (p (ix i)).m (M (ix i))
        ((p (ix i)).siteHeights (hμ (ix i)) (w (ix i)))
        ((p (ix i)).d.coords (p (ix i)).ε (p (ix i)).qs (w (ix i)))
        ((p (ix i)).coords (hμ (ix i)) (w (ix i))) (G i))
      m' M' hd chart hg.right.right.right.left
      hg.right.right.right.right (hr.pull ix) hb
  exact siteProducts seed rows

theorem siteCoded_pt (g : Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hr : Room R (fun i => (p i).m) M true) :
    PT R x (fun i => table ((p i).indexCoded (hμ i) (M i))
      ((p i).orderCoded (hμ i) (M i) g).data) := by
  have hn := ScalarRaw.length (base_pt h)
  have hm := depth_pt 17 (inverse h)
  have hH := planHeight h
  unfold Request.indexCoded Request.orderCoded
  apply PT.sigmaNames (sites_pt hn hH hm)
  intro κ ix G y hy hg
  have h' := hy.comp (h.pull ix)
  have m' := hy.comp (hm.pull ix)
  have M' := hy.comp (hM.pull ix)
  have chart : Coordinates (R ∘ ix) y (fun i => (p (ix i)).siteCoords false (G i)) :=
     siteChart (G := G) h' (w := fun _ => false) (PT.const hy.input _) hg
  have hb := siteRoom (fun i => hμ (ix i)) h' (fun _ => false) G
  have hd := hg.right.right.left
  have seed := (hr.pull ix).genSeed (d := fun i => (G i).d) m' M' hd
  have rows := g.short_pt (s := fun i => ((G i).lo,(G i).hi)) (v := fun i => ((G i).left,(G i).right))
      (T := fun i => (p (ix i)).siteCoords false (G i)) (M := M ∘ ix)
      (H₀ := fun i => (G i).Header ((p (ix i)).siteHeights (hμ (ix i)) false) (M (ix i)))
      (d := fun i => (G i).d)
      (fun i => Incidence.siteHeader_eq (p (ix i)).m (M (ix i))
        ((p (ix i)).siteHeights (hμ (ix i)) false)
        ((p (ix i)).d.coords (p (ix i)).ε (p (ix i)).qs false)
        ((p (ix i)).coords (hμ (ix i)) false) (G i))
      (hy.comp (hn.pull ix)) m' M' hd chart hg.right.right.right.left
      hg.right.right.right.right (hr.pull ix) hb
  exact siteProducts seed rows

end
end IntervalSums.Machine.GramLP
