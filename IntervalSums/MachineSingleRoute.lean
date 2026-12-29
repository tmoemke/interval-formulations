/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleActive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The stopping test for a routed mark -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
open Words.Dimensions Words.Threshold

variable {h z l d : ι → ℕ} {u : (i : ι) → Fin (2^k i)}
    {s : (i : ι) → Ordinary.State (n i) (H i) (D i) (S i)}
    {b p q : (i : ι) → Option (Fin (2^k i))}
    {v : (i : ι) → Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))}

def nextMark {n H D k : ℕ} {S : Type} (h z : ℕ)
    (p q : Option (Fin (2^k))) :
    Flow.Branch (Ordinary.State n H D S) → Prop
  | .leaf => False
  | .unary u => active id h z (u,p)
  | .split u v => active id h z (u,p) ∨ active id h z (v,q)

theorem nextMark_pt {c : (i : ι) → Flow.Branch (Ordinary.State (n i) (H i) (D i) (S i))}
    (hk : PT R x (fun i => ticks (k i)))
    (hh : PT R x (fun i => ticks (h i))) (hz : PT R x (fun i => field (z i)))
    (hp : PT R x (fun i => Catalog.opt Catalog.fin (p i)))
    (hq : PT R x (fun i => Catalog.opt Catalog.fin (q i)))
    (hc : PT R x (fun i => Catalog.branch (Catalog.state (sk i)) (c i))) :
    TestsPT R x (fun i => nextMark (h i) (z i) (p i) (q i) (c i)) := by
  apply hc.byBranch
  · intro κ ix ec
    exact PT.falseBit (hk.input.pull ix) (fun i => by simp [ec,nextMark])
  · intro κ ix u ec hu
    exact (active_pt (hk.pull ix) (hh.pull ix) (hz.pull ix) hu (hp.pull ix)).iffBit
      (fun i => by simp [ec,nextMark])
  · intro κ ix u w ec hu hw
    exact (bit_or (active_pt (hk.pull ix) (hh.pull ix) (hz.pull ix) hu (hp.pull ix))
      (active_pt (hk.pull ix) (hh.pull ix) (hz.pull ix) hw (hq.pull ix))).iffBit
      (fun i => by simp [ec,nextMark])

theorem nextMark_iff {n H D k : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} (h z : ℕ)
    (v : Decor P X δ H D (TurnRead.rules k)) :
    nextMark h z v.val.2.2.1 v.val.2.2.2 v.val.1.val.2.2 ↔
      Route.onward (Decorated.grammar P X δ H D (TurnRead.rules k)) (active id h z) v := by
  unfold Route.onward Route.carries
  simp only [System.port,Decorated.grammar,Decorated.kids,Decorated.base,Ordinary.kids]
  cases v.val.1.val.2.2 <;> simp [nextMark,Decorated.pair]

theorem markGate_pt (hk : PT R x (fun i => ticks (k i)))
    (hh : PT R x (fun i => ticks (h i))) (hz : PT R x (fun i => field (z i)))
    (hv : PT R x (fun i => LPPT.tuple (sk i) (ak i) (v i))) :
    PT R x (fun i => [markGate (h i) (z i) (v i)]) := by
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  have a := source_pt hh hv.left.left hv.right.left
  have b := active_pt hk hh hz hv.left.left hv.right.left
  have c := nextMark_pt hk hh hz hv.right.right.left hv.right.right.right hv.left.right.right
  apply ((bit_or a b).andBit (bit_not c)).eq
  intro i
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  rw [ScalePT.bit_true,markGate_iff,verifies,nextMark_iff]

end IntervalSums.Machine.Single
