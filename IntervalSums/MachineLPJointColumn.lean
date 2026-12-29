/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPJointList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Listing the complete compressed pair columns -/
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

theorem pairList_pt (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hM : PT R x (fun i => ticks (M i)))
    (hr : Yield.Room R (fun i => (p i).m) M true) :
    PT R x (fun i => table ((p i).pairCode (hμ i) (M i))
      ((p i).pairList (hμ i) (M i) g).data) := by
  have hm := depth_pt 17 (inverse h)
  have ht := Yield.expanded_pt (ScalarRaw.length (base_pt h)) (planHeight h) hm hr.depth
  unfold Request.pairCode Request.pairList
  apply PT.sigmaNames (addressTable h)
  intro κ ix z y hy hz
  apply productTable (hy.comp ((hr.gen hm hM).pull ix))
  apply PT.sigmaNames (hy.comp (ht.pull ix))
  intro κ' j τ u hu hτ
  apply PT.sigmaNames (l := fun _ => Yield.patterns.input) (f := fun _ => Yield.patterns.code)
    (PT.const hu.input _)
  intro κ'' l a v hv ha
  let f := ix ∘ j ∘ l
  have hf := hv.comp ((hu.comp (hy.pull j)).pull l)
  exact fourList_pt g (fun i => hμ (f i)) (hf.comp (h.pull f)) (hf.comp (hM.pull f))
    (hv.comp ((hu.comp (hz.pull j)).pull l)) (hv.comp (hτ.pull l)) ha (hr.pull f)

end
end IntervalSums.Machine.GramLP
