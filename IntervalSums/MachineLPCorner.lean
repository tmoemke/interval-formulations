/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPUp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Projections and physical cuts of a labelled turn -/
namespace IntervalSums.Machine.Gate
open Single
open Flow.TreeGram.Automaton
open Signed.Gram

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K m M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions Words.Dimensions RankData
open TurnRead.Physical.Build.Closed

variable {b : ι → Fin 16} {d : (i : ι) → Fin (Full.cap (m i))} {C : ι → Cuts}
    {u : ι → ℕ} {a : (i : ι) → ShortHeader.Query (m i)}

variable {v : (i : ι) → Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))}

theorem pivot (hv : PT R x (fun i => (label) i (v i))) :
    PT R x (fun i => ticks (Decorated.pivotAt (v i))) := by
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  dsimp only at hv
  have st := hv.left.left
  apply hv.left.right.left.byMove
  · intro κ ix eq
    exact (st.ordLo.pull ix).eq (fun i => by simp only [Function.comp_apply,Decorated.pivotAt,eq])
  · intro κ ix eq
    exact (st.ordHi.nextTicks.pull ix).eq (fun i => by simp only [Function.comp_apply,Decorated.pivotAt,eq])
  · intro κ ix eq
    exact (st.ordLo.pull ix).eq (fun i => by simp only [Function.comp_apply,Decorated.pivotAt,eq])
  · intro κ ix j a eq hj ha
    have cmp := st.ordLevel.countNat.decNatEq (PT.const hv.input (field 0))
    exact ((cmp.pull ix).ite (st.ordLo.pull ix) hj.nextTicks).eq (fun i => by
      simp only [Function.comp_apply,Decorated.pivotAt,eq,decide_eq_true_eq]
      split <;> rfl)

structure Node (R : ι → ℕ) (x : ι → Tape) (C : ι → Cuts) (u : ι → ℕ) : Prop where
  level : PT R x (fun i => ticks (u i))
  left : PT R x (fun i => ticks (C i).lo)
  right : PT R x (fun i => ticks (C i).hi)
  split : PT R x (fun i => ticks (C i).split)

theorem Node.pull {κ : Type} (h : Node R x C u) (ix : κ → ι) :
    Node (R ∘ ix) (x ∘ ix) (C ∘ ix) (u ∘ ix) :=
  ⟨h.level.pull ix,h.left.pull ix,h.right.pull ix,h.split.pull ix⟩

theorem node (hv : PT R x (fun i => (label) i (v i))) :
    Node R x (fun i => Position.corners (v i)) (fun i => (Decorated.src (v i)).1.level.val) := by
  have hp := pivot hv
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  dsimp only at hv
  have st := hv.left.left
  exact ⟨st.ordLevel,st.ordLo,st.ordHi.nextTicks,hp⟩

theorem labelled (hv : PT R x (fun i => (label) i (v i))) :
    PT R x (fun i => [(Decorated.src (v i)).2.isSome]) := by
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  dsimp only at hv
  apply hv.right.left.byOption
  · intro κ ix eq
    exact (PT.const (hv.input.pull ix) [false]).eq (fun i => by simp only [Function.comp_apply,eq,Option.isSome_none])
  · intro κ ix z eq hz
    exact (PT.const hz.input [true]).eq (fun i => by simp only [Function.comp_apply,eq,Option.isSome_some])

end IntervalSums.Machine.Gate
