/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Locating the physical cut returned by a terminal -/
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

open Comparison.Pivot.Band.MarkRoute
open Words.Dimensions Words.Threshold

variable {h z l d : ι → ℕ} {u : (i : ι) → Fin (2^k i)}
    {s : (i : ι) → Ordinary.State (n i) (H i) (D i) (S i)}
    {b p q : (i : ι) → Option (Fin (2^k i))}
    {v : (i : ι) → Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))}

def divider {n : ℕ} {A : Type} (l u : ℕ) : Ordinary.Move n A → ℕ
  | .left => u+1
  | .take j _ => j.val+1
  | _ => l

theorem divider_pt {a : (i : ι) → Ordinary.Move (n i) (A i)}
    (hs : PT R x (fun i => Catalog.state (sk i) (s i)))
    (ha : PT R x (fun i => Catalog.action (ak i) (a i))) :
    PT R x (fun i => ticks (divider (s i).lo.val (s i).hi.val (a i))) := by
  apply ha.byMove
  · intro κ ix eq
    exact (hs.ordLo.pull ix).eq (fun i => by simp [eq,divider])
  · intro κ ix eq
    exact ((tick_add hs.ordHi (b := fun _ => 1) (PT.const ha.input _)).pull ix).eq
      (fun i => by simp [eq,divider])
  · intro κ ix eq
    exact (hs.ordLo.pull ix).eq (fun i => by simp [eq,divider])
  · intro κ ix j d eq hj hd
    exact (tick_add hj (b := fun _ => 1) (PT.const hj.input _)).eq
      (fun i => by simp [eq,divider])

theorem cut_eq {n H D k : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} (h z : ℕ)
    (v : Decor P X δ H D (TurnRead.rules k)) :
    cut id h z v =
      (let s := v.val.1.val.1
       let a := origin id h (s,v.val.2.1)
       if z ≤ a then s.lo.val else if a + 2^s.level.val ≤ z then s.hi.val+1 else
        divider s.lo.val s.hi.val v.val.1.val.2.1) := by
  unfold cut
  simp only [Decorated.src,Ordinary.src,Decorated.base,Ordinary.move]
  cases v.val.1.val.2.1 <;> rfl

theorem cut_pt (hh : PT R x (fun i => ticks (h i))) (hz : PT R x (fun i => field (z i)))
    (hv : PT R x (fun i => LPPT.tuple (sk i) (ak i) (v i))) :
    PT R x (fun i => ticks (cut id (h i) (z i) (v i))) := by
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  have st := hv.left.left
  have a := origin_pt hh st hv.right.left
  have j := divider_pt st hv.left.right.left
  have r := tick_add st.ordHi (b := fun _ => 1) (PT.const hv.input _)
  exact ((hz.decNatLe a).ite st.ordLo
    (((a.addNat st.ordLevel.powTwo).decNatLe hz).ite r j)).eq
    (fun i => by simp only [cut_eq,decide_eq_true_iff]; split_ifs <;> rfl)

theorem threshold_pt (hh : PT R x (fun i => ticks (h i)))
    (hd : PT R x (fun i => ticks (d i))) (hl : PT R x (fun i => field (l i))) :
    PT R x (fun i => field (threshold (h i) (d i) (l i))) :=
  ((((hl.mulNat hh.powTwo).addNat hd.powTwo).subNat (b := fun _ => 1)
    (PT.const hh.input _))).divNat hd.powTwo

end IntervalSums.Machine.Single
