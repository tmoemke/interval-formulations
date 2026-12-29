/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPFrameRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Access to physical parameters from a compact frame plan -/
namespace IntervalSums.Machine.GramLP.FrameData
open Single
open Flow.TreeGram.Automaton
open Signed.Gram

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K m M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform
open Comparison.Pivot.Band

section
variable {n m M H D k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ}

theorem slot_facts (T : ℕ → ℕ → ℚ) (v : Decor P X δ H D (TurnRead.rules k))
    (W : Skeleton n m 16) (s : PhysicalSeeds m M) (b : Fin 16) (j : Source m) :
    let z := FramePlan.coded T M v W s b j
    z.seed = s j.1 ∧ z.coord = T z.loc.height ∧ z.f+1 ≤ Packets.digits n := by
  dsimp only [FramePlan.coded,FramePlan.fromKey]
  split
  · exact ⟨rfl,rfl,Nat.succ_pos _⟩
  next y _ => exact ⟨rfl,rfl,y.2.1.2.isLt⟩

end
variable {v : (i : ι) → Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))}
variable {W : (i : ι) → Skeleton (n i) (m i) 16} {T : ι → ℕ → ℕ → ℚ}

theorem supports (hn : PT R x (fun i => ticks (n i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hb : FrameBudget R n m M)
    (hv : PT R x (fun i => (label) i (v i)))
    (hW : PT R x (fun i => (skeletons (n i) (m i)).code (W i))) (hT : Gate.Coords R x T) :
    Supports R x (fun i => FramePlan.coded (T i) (M i) (v i) (W i)) := by
  constructor
  intro κ ix y b s hy hcol hs
  constructor
  intro κ' l z j hz hj
  let g := ix ∘ l
  have a := hz.comp (hy.pull l)
  have d := Gate.slot_pt (fun i => s (l i)) (a.comp (hn.pull g)) (a.comp (hm.pull g))
    (a.comp (hM.pull g)) (a.comp (hv.pull g)) (a.comp (hW.pull g))
    (hz.comp (hcol.pull l)) hj (hT.move g a)
  have e := fun i => slot_facts (T (g i)) (v (g i)) (W (g i)) (s (l i)) (b (l i)) (j i)
  refine ⟨d,(hb.digits.pull g).mono (fun i => Nat.pow_le_pow_right (by decide) (e i).2.2),
    (seed_at (hz.comp (hs.pull l)) hj).eq (fun i => congrArg _ (e i).1.symm),?_⟩
  unfold Gate.slot at d
  intro τ t w k hw hk
  exact ((hT.move g a).row d.right.left t w k hw hk).eq (fun i =>
    congrArg ratField (congrFun (e (t i)).2.1.symm (k i)))

end IntervalSums.Machine.GramLP.FrameData
