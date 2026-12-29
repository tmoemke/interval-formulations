/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldOptions
public import IntervalSums.MachineYieldBranches

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The nine bucket checks for the compressed tag -/
namespace IntervalSums.Machine.Yield
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram TurnRead.Physical.Direct Single Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n H D k m M h : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
    {G : (i : ι) → Site (n i) (H i) (m i)}
    {t : (i : ι) → Fin (n i+1)}

local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

variable {τ : (i : ι) → PairTag (n i) (H i) (m i)}

theorem checkBuckets (hH : PT R x (fun i => ticks (H i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hg : PT R x (fun i => named (τ i))) :
    Single.Ready R x (label) (fun i => Literal.bucketsTest (t i) (h i) (τ i)) := by
  have a : PT R x (fun _ => table patterns.code patterns.input.data) := PT.const hm.input _
  have g : PT R x (fun i => ticks (τ i).1.2.1.val) := hg.left.right.left
  unfold Literal.bucketsTest
  apply Ready.allOf a (fun _ => patterns.inj)
  · exact (Bound.const R (2^Fintype.card (Bool → Option Bool))).mono
      (fun i => Test.states_all _ (fun j => (show Fintype.card Bool ≤ 2 by simp)))
  intro κ ix y s hy hs
  have hl := bands_pt (sel := s) (hy.comp (hH.pull ix)) (hy.comp (hm.pull ix))
    (hy.comp (hh.pull ix)) (hy.comp (g.pull ix)) (fun b => atSide (e := fun _ => choice)
      (f := s) hs b)
  exact Ready.bucketTest (hy.comp (ht.pull ix)) (hy.comp (hh.pull ix)) hl
    (value_pt (τ := fun i => τ (ix i)) (hy.comp (hg.pull ix)) hs)

theorem bySide {A : ι → Type} {e : (i : ι) → A i → Tape}
    {f : (i : ι) → Bool → A i} {b : ι → Bool} (h : PT R x (fun i => pair (e i) (f i)))
    (hb : PT R x (fun i => [b i])) :
    PT R x (fun i => e i (f i (b i))) :=
  (hb.ite h.right h.left).eq fun i => by cases b i <;> rfl

theorem fallback {A : ι → Type} {e : (i : ι) → A i → Tape}
    {s : (i : ι) → Option (A i)} {d : (i : ι) → A i}
    (hs : PT R x (fun i => Catalog.opt (e i) (s i))) (hd : PT R x (fun i => e i (d i))) :
    PT R x (fun i => e i ((s i).getD (d i))) := by
  apply hs.byOption
  · intro κ ix h
    exact (hd.pull ix).eq fun i => by simp [h]
  · intro κ ix a h ha
    exact ha.eq fun i => by simp [h]

theorem siteAt {u : ι → Bool × Bool} {v : ι → Bool → Option Bool}
    (hl : ∀ i, h i ≤ H i)
    (hh : PT R x (fun i => ticks (h i))) (hg : PT R x (fun i => named (τ i)))
    (hv : PT R x (fun i => patterns.code (v i)))
    (hu : PT R x (fun i => pairKey Single.flag Single.flag (u i))) :
    PT R x (fun i => site (Literal.sitesAtHeight (H i) (h i) (hl i) (τ i) (v i) (u i))) := by
  let base : (i : ι) → Site (n i) (H i) (m i) := fun i =>
    let z := (τ i).1.2.2.2.2.2
    ⟨⟨h i,Nat.lt_succ_of_le (hl i)⟩,none,Upper.NamedKey.PatternRoles.singleton (m i),
      z.1,z.2,z.1,z.2⟩
  let sel := fun i => (if (u i).1 then (τ i).1.1 else v i) (u i).2
  have b := hg
  unfold named name at b
  have z := b.left.right.right.right.right.right
  have hb : PT R x (fun i => site (base i)) :=
    hh.pair ((PT.const hh.input (choice none)).pair ((PT.const hh.input (ticks 0)).pair (z.pair z)))
  have d : PT R x (fun i => pair choice (if (u i).1 then (τ i).1.1 else v i)) :=
    (hu.left.ite b.left.left hv).eq (fun i => by split <;> rfl)
  have f : PT R x (fun i => choice (sel i)) := bySide d hu.right
  have g := bySide b.right.left hu.right
  have selected : PT R x (fun i => Catalog.opt site ((sel i).bind ((τ i).2.1 (u i).2))) := by
    apply f.byOption
    · intro κ ix he
      exact (PT.const (hh.input.pull ix) [false]).eq fun i => by simp [he,Catalog.opt]
    · intro κ ix a he ha
      exact (bySide (g.pull ix) ha).eq fun i => by simp [he]
  exact fallback selected hb

end
end IntervalSums.Machine.Yield
