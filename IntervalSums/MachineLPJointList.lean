/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPJointReady
public import IntervalSums.MachineYieldDirect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The four compressed records in each supplemental column -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open Upper Upper.NamedKey Upper.NamedKey.GridFit
open Enumerate (Input)

set_option maxHeartbeats 115000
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
    (a : Bool → Option Bool)

def fourList (g : Yield.Rows) :
    Input (Slice M (p.siteHeights hμ false) (pairSites p.P p.model z τ a)) :=
  allPairs fun b =>
    let G := pairSites p.P p.model z τ a b
    g.shortOrder (T := p.siteCoords false G) (s := (G.lo,G.hi)) (v := (G.left,G.right))
      (d := G.d) (M := M) (Incidence.siteHeader_eq _ M _ _ (p.coords hμ false) G)

def fourKey : Slice M (p.siteHeights hμ false) (pairSites p.P p.model z τ a) → Tape :=
  pairsKey (fun _ => Yield.shortKey)

def pairList (g : Yield.Rows) : Input (PairColumn p.m M p.P p.model p.μ hμ) :=
  sigmaOrder p.zs (fun z => prodOrder (physical p.m M).input
    (sigmaOrder (Yield.expanded n p.model.H p.m)
      (fun τ => sigmaOrder Yield.patterns.input (fun a => p.fourList hμ M z τ a g))))

def pairCode [DecidableEq Z] : PairColumn p.m M p.P p.model p.μ hμ → Tape :=
  sigmaKey p.address fun z => Machine.pairKey (physical p.m M).code
    (sigmaKey Yield.named fun τ => sigmaKey Yield.patterns.code (p.fourKey hμ M z τ))

theorem pairCode_inj [DecidableEq Z] : Function.Injective (p.pairCode hμ M) :=
  sigma_inj p.address_inj fun _ => Catalog.pair_inj (physical p.m M).inj
    (sigma_inj Yield.named_inj fun _ => sigma_inj Yield.patterns.inj fun _ =>
      pairsKey_inj fun _ => Yield.shortKey_inj)

end Request

theorem pairSites_pt (hz : PT R x (fun i => (p i).address (z i)))
    (ht : PT R x (fun i => Yield.named (τ i)))
    (ha : PT R x (fun i => Yield.patterns.code (a i))) (b : Bool × Bool) :
    PT R x (fun i => Yield.site (pairSites (p i).P (p i).model (z i) (τ i) (a i) b)) := by
  have t := Yield.siteAt (u := fun _ => b) (v := a) (τ := τ)
    (fun i => Literal.F_le (p i).P (p i).model (z i) (p i).F) (addressLevel hz) ht ha
    (PT.const hz.input _)
  exact t.eq fun i => by rw [Literal.sitesAtHeight_eq]

theorem fourList_pt (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hz : PT R x (fun i => (p i).address (z i)))
    (ht : PT R x (fun i => Yield.named (τ i)))
    (ha : PT R x (fun i => Yield.patterns.code (a i)))
    (hr : Yield.Room R (fun i => (p i).m) M true) :
    PT R x (fun i => table ((p i).fourKey (hμ i) (M i) (z i) (τ i) (a i))
      ((p i).fourList (hμ i) (M i) (z i) (τ i) (a i) g).data) := by
  unfold Request.fourKey Request.fourList
  apply Single.pairs_pt
  intro b
  let G := fun i => pairSites (p i).P (p i).model (z i) (τ i) (a i) b
  have hg := pairSites_pt hz ht ha b
  have chart : Coordinates R x (fun i => (p i).siteCoords false (G i)) :=
    siteChart (G := G) (w := fun _ => false) h (PT.const h.input _) hg
  exact g.short_pt (s := fun i => ((G i).lo,(G i).hi))
    (v := fun i => ((G i).left,(G i).right)) (d := fun i => (G i).d)
    (fun i => Incidence.siteHeader_eq _ (M i) _ _ ((p i).coords (hμ i) false) (G i))
    (ScalarRaw.length (base_pt h)) (depth_pt 17 (inverse h)) hM hg.right.right.left chart
    hg.right.right.right.left hg.right.right.right.right hr (siteRoom hμ h (fun _ => false) G)

end
end IntervalSums.Machine.GramLP
