/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldSupplement
public import IntervalSums.MachineYieldOrders
public import IntervalSums.MachineSingleFlags

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The pair of direct address records -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open TurnRead.Physical.Build.Closed

set_option maxHeartbeats 95000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option quotPrecheck false
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

open Upper Upper.NamedKey Upper.NamedKey.GridFit
open Enumerate (Input)

variable {τ : (i : ι) → Tag (n i) (p i).m} {seed : (i : ι) → PhysicalSeeds (p i).m (M i)}

namespace Request

variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
    (hμ : ∀ j, 0 ≤ p.μ j) (w : Bool) (M : ℕ) (z : Z) (τ : Tag n p.m)

theorem atLevel_eq : ∀ i, (p.atLevel w z i : ℝ) =
    (TurnRead.Physical.heights p.P p.model p.μ hμ w).T
    (RankData.level p.P (Scale.levels p.P p.model) z) i := by
  intro i
  have e : p.F.level z = RankData.level p.P (Scale.levels p.P p.model) z := congrFun p.F.level_eq z
  rw [← e]
  exact p.coords hμ w _ i

def rowList (g : Yield.Rows) : Input (PairRows M p.P p.model p.μ hμ w z τ) :=
  allFlags fun b => g.rawOrder (Literal.computed_distance p.P p.model z τ b p.F)
    (Literal.computed_header p.P p.model p.μ hμ w z τ b p.F (p.atLevel w z)
      (p.atLevel_eq hμ w z) M)

def rowKey : PairRows M p.P p.model p.μ hμ w z τ → Tape :=
  flagsKey (fun _ => Yield.rawKey)

def directList (g : Yield.Rows) : Input (Column p.m M p.P p.model p.μ hμ w) :=
  sigmaOrder p.zs (fun z => prodOrder (physical p.m M).input
    (sigmaOrder (Yield.tags n p.m).input (fun τ => p.rowList hμ w M z τ g)))

def directKey [DecidableEq Z] : Column p.m M p.P p.model p.μ hμ w → Tape :=
  sigmaKey p.address fun z => pairKey (physical p.m M).code
    (sigmaKey Yield.name (p.rowKey hμ w M z))

theorem directKey_inj [DecidableEq Z] : Function.Injective (p.directKey hμ w M) :=
  sigma_inj p.address_inj fun _ => Catalog.pair_inj (physical p.m M).inj
    (sigma_inj (Yield.tags n p.m).inj fun _ => flagsKey_inj fun _ => Yield.rawKey_inj)

end Request

theorem rowList_pt (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hz : PT R x (fun i => (p i).address (z i)))
    (hw : PT R x (fun i => [w i])) (hM : PT R x (fun i => ticks (M i)))
    (ht : PT R x (fun i => Yield.name (τ i)))
    (hr : Yield.Room R (fun i => (p i).m) M false) :
    PT R x (fun i => table ((p i).rowKey (hμ i) (w i) (M i) (z i) (τ i))
      ((p i).rowList (hμ i) (w i) (M i) (z i) (τ i) g).data) := by
  have hm := depth_pt 17 (inverse h)
  have hh := addressLevel hz
  have hH := planHeight h
  have hT : Coordinates R x (fun i => (p i).atLevel (w i) (z i)) := fun ix => chart h hw hz ix
  unfold Yield.name at ht
  have hd := fun b => distance_pt (sel := fun i => (τ i).1) b hH hm hh
    ht.right.left (Yield.atSide ht.left b)
  unfold Request.rowKey Request.rowList
  apply flags_pt
  intro b
  exact g.raw_pt _ _ hm hM (hd b) hT (Yield.atSide ht.right.right.right.right.left b)
    ht.right.right.right.right.right hr (chartRoom (z := z) (w := w) hμ h _ _)

theorem productTable {A B : ι → Type} {e : (i : ι) → A i → Tape}
    {f : (i : ι) → B i → Tape} {l : (i : ι) → Input (A i)} {q : (i : ι) → Input (B i)}
    (h : PT R x (fun i => table (e i) (l i).data)) (hv : PT R x (fun i => table (f i) (q i).data)) :
    PT R x (fun i => table (pairKey (e i) (f i)) (prodOrder (l i) (q i)).data) :=
  h.depProduct hv

theorem directList_pt (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input))
    (hw : PT R x (fun i => [w i])) (hM : PT R x (fun i => ticks (M i)))
    (hr : Yield.Room R (fun i => (p i).m) M false) :
    PT R x (fun i => table ((p i).directKey (hμ i) (w i) (M i))
      ((p i).directList (hμ i) (w i) (M i) g).data) := by
  have hm := depth_pt 17 (inverse h)
  have ht := Yield.generate (ScalarRaw.length (base_pt h)) hm hr.depth
  simp only [Yield.name_eq] at ht
  unfold Request.directKey Request.directList
  apply PT.sigmaNames (addressTable h)
  intro κ ix z y hy hz
  apply productTable (hy.comp ((hr.gen hm hM).pull ix))
  apply PT.sigmaNames (hy.comp (ht.pull ix))
  intro κ' j τ u hu hτ
  let f := ix ∘ j
  have hf := hu.comp (hy.pull j)
  exact rowList_pt g (fun i => hμ (f i)) (hf.comp (h.pull f)) (hu.comp (hz.pull j))
    (hf.comp (hw.pull f)) (hf.comp (hM.pull f)) hτ (hr.pull f)

end
end IntervalSums.Machine.GramLP
