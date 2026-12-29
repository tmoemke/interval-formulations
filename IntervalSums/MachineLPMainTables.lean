/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrames
public import IntervalSums.MachineListingDep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Tuple and frame tapes in both branches -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper Upper.Uniform
open TurnRead.Physical.Build.Closed Single
open Enumerate (Input)
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 135000
set_option maxRecDepth 8192

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {w : ι → Bool}

open ReaderData


theorem listing_table {A : ι → Type} {t : (i : ι) → Listing (A i)}
    (h : PT R x (fun i => (t i).tape)) :
    PT R x (fun i => table (t i).code (t i).input.data) := h

theorem columnRows {A B : ι → Type} {D : (i : ι) → A i → B i → Type}
    {l : (i : ι) → Input (A i)} {f : (i : ι) → A i → Tape}
    {k : (i : ι) → Input (B i)} {g : (i : ι) → B i → Tape}
    (q : (i : ι) → ∀ a b, Input (D i a b)) (e : (i : ι) → ∀ a b, D i a b → Tape)
    (ha : PT R x (fun i => table (f i) (l i).data))
    (hb : PT R x (fun i => table (g i) (k i).data))
    (body : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (a : (i : κ) → A (ix i))
      (b : (i : κ) → B (ix i)), PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun i => f (ix i) (a i)) → PT (R ∘ ix) y (fun i => g (ix i) (b i)) →
      PT (R ∘ ix) y (fun i => table (e (ix i) (a i) (b i)) (q (ix i) (a i) (b i)).data)) :
    PT R x (fun i => table (sigmaKey (f i) (fun a => sigmaKey (g i) (e i a)))
      (sigmaOrder (l i) (fun a => sigmaOrder (k i) (q i a))).data) := by
  apply PT.sigmaNames ha
  intro κ ix a y hy hv
  apply PT.sigmaNames (l := fun i => k (ix i)) (hy.comp (hb.pull ix))
  intro κ' j b z hz hW
  exact body (ix ∘ j) z (fun i => a (j i)) b (hz.comp (hy.pull j)) (hz.comp (hv.pull j)) hW

namespace Request
variable {S A I Z : Type} {n : ℕ} [Fintype I] [Nonempty I]
    (p : Request S A I Z n)

def symbol : p.Tuple → Tape := LPPT.tuple p.sk p.ak
theorem symbol_inj : Function.Injective p.symbol := LPPT.tuple_inj p.sk_inj p.ak_inj

abbrev core := Σ v : p.Tuple, Σ W : Skeleton n p.m 16, (p.physicalPlan v W).Column

end Request

theorem symbols (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε)) :
    PT R x (fun i => table (p i).symbol ((p i).choices (p i).model (p i).k).data) := by
  have hr : Bound R (resource p) := (h.output.inc 2).mul hu
  have hd := hr.trans (bDigits _ _ _ _ (fun i => (p i).he))
  have hk := hr.trans (bMemory _ _ _ _)
  exact (alphabets (V := fun i => (p i).model) h
    (fun i => (p i).d.matches (p i).ε (p i).qs (p i).hn (p i).he (p i).h1)
    (memory h) hd hk).2

abbrev LocalFrames (R : ι → ℕ) (x : ι → Tape)
    (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) :=
  Frames R x p (fun i => (p i).directOrder) (fun i => (p i).weighted)

abbrev PhysicalFrames (R : ι → ℕ) (x : ι → Tape)
    (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) :=
  Frames R x p (fun i => (p i).physicalOrder) (fun _ => false)

namespace LocalFrames

variable (b : LocalFrames R x p)

def keys (i : ι) : FullColumn (p i).localPlan → Tape :=
  sigmaKey (p i).symbol (fun v =>
    sigmaKey (headers (n i) (p i).m (p i).directOrder).code (fun W => b.code i v (skeleton W)))

theorem keys_inj (i : ι) : Function.Injective (b.keys i) :=
  sigma_inj (p i).symbol_inj (fun v => sigma_inj (Listing.inj _) (fun W => b.inj i v (skeleton W)))

def order (i : ι) : Input (FullColumn (p i).localPlan) :=
  sigmaOrder ((p i).choices (p i).model (p i).k) (fun v =>
    sigmaOrder (headers (n i) (p i).m (p i).directOrder).input (fun W => b.rows i v (skeleton W)))

theorem table_pt (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = true) :
    PT R x (fun i => table (b.keys i) (b.order i).data) := by
  have hm := depth_pt 17 (inverse h)
  let t := fun i => headers (n i) (p i).m (p i).directOrder
  exact columnRows (l := fun i => (p i).choices (p i).model (p i).k)
    (k := fun i => (t i).input) (g := fun i => (t i).code) (f := fun i => (p i).symbol)
    (D := fun i v W => ((p i).localPlan v W).Column)
    (fun i v W => b.rows i v (skeleton W)) (fun i v W => b.code i v (skeleton W))
    (symbols h hu) (listing_table (headers_pt hn h hu hs))
    (fun ix y v W hy hv hW => b.write ix y v (fun i => skeleton (W i)) hy hv
      (Gate.skeleton_pt (hy.comp (hm.pull ix)) hW))

end LocalFrames

namespace PhysicalFrames
variable (b : PhysicalFrames R x p)

def inner (i : ι) : (p i).core → Tape :=
  sigmaKey (p i).symbol (fun v => sigmaKey (skeletons (n i) (p i).m).code (b.code i v))

theorem inner_inj (i : ι) : Function.Injective (b.inner i) :=
  sigma_inj (p i).symbol_inj (fun v => sigma_inj (Listing.inj _) (b.inj i v))

def inside (i : ι) : Input (p i).core :=
  sigmaOrder ((p i).choices (p i).model (p i).k) (fun v =>
    sigmaOrder (skeletons (n i) (p i).m).input (b.rows i v))

theorem inner_pt (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = false) :
    PT R x (fun i => table (b.inner i) (b.inside i).data) := by
  let t := fun i => skeletons (n i) (p i).m
  exact columnRows (l := fun i => (p i).choices (p i).model (p i).k)
    (k := fun i => (t i).input) (g := fun i => (t i).code) (f := fun i => (p i).symbol)
    (D := fun i v W => ((p i).physicalPlan v W).Column) b.rows b.code
    (symbols h hu) (listing_table (skeletons_pt hn h hu hs)) b.write

end PhysicalFrames
end
end IntervalSums.Machine.GramLP
