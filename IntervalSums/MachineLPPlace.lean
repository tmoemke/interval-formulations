/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPCorner
public import IntervalSums.MachineLPPosition
public import IntervalSums.MachineSingleRoot
public import IntervalSums.GramInputReadersPlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Tuple coordinates and the physical placement of a source -/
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
variable {j : (i : ι) → Source (m i)} {T : ι → ℕ → ℕ → ℚ}

structure Coords (R : ι → ℕ) (x : ι → Tape) (T : ι → ℕ → ℕ → ℚ) : Prop where
  run : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (h t : κ → ℕ),
    PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => ticks (h i)) →
    PT (R ∘ ix) y (fun i => ticks (t i)) →
    PT (R ∘ ix) y (fun i => ratField (T (ix i) (h i) (t i)))

theorem Coords.move {κ : Type} {y : κ → Tape} (h : Coords R x T) (ix : κ → ι)
    (hy : PT (R ∘ ix) y (x ∘ ix)) : Coords (R ∘ ix) y (T ∘ ix) :=
  ⟨fun l _ _ _ hu => h.run (ix ∘ l) _ _ _ (hu.comp (hy.pull l))⟩

theorem Coords.pull {κ : Type} (h : Coords R x T) (ix : κ → ι) :
    Coords (R ∘ ix) (x ∘ ix) (T ∘ ix) :=
  ⟨fun l => h.run (ix ∘ l)⟩

theorem Coords.row (h : Coords R x T) (hu : PT R x (fun i => ticks (u i))) :
    Coordinates R x (fun i => T i (u i)) :=
  fun l _ _ hy => h.run l _ _ _ hy (hy.comp (hu.pull l))

noncomputable def place {m : ℕ} (C : Cuts) (n u : ℕ) (b : Fin 16) (j : Source m) :=
  Frame.encode (ticks (C.ref Cuts.colors b j)) (Frame.encode (Catalog.fin (C.addressCut n b j))
    (Frame.encode (ticks (Cuts.levelAt u j)) (Catalog.opt flag (Cuts.addressSide b j))))

theorem place_pt
    (hn : PT R x (fun i => ticks (n i))) (hc : Node R x C u)
    (hb : PT R x (fun i => Catalog.fin (b i))) (hj : PT R x (fun i => source (j i))) :
    PT R x (fun i => place (C i) (n i) (u i) (b i) (j i)) := by
  classical
  unfold source raw at hj
  apply Single.bySum hj.right
  · intro κ ix t eq ht
    have e := edge (hc.left.pull ix) (hc.right.pull ix) (hc.split.pull ix)
      (hb.pull ix) (hj.left.pull ix) ht
    have test := (hb.pull ix).fixedMap Catalog.fin_inj (fun j => [decide (Cuts.readingRight j)])
    have r := test.ite (minTicks e (hn.pull ix))
      (minTicks (Words.Threshold.tick_sub e (b := fun _ => 1) (PT.const ht.input _)) (hn.pull ix))
    apply (e.pair (r.pair
      ((Words.Threshold.tick_sub (hc.level.pull ix) ht).pair (PT.const ht.input [false])))).eq
    intro i
    simp only [Function.comp_apply,place,Cuts.addressCut,Cuts.addressSide,Cuts.physicalCut,eq,
      Cuts.ref,Cuts.levelAt,Rising.edge,Rising.site,Catalog.fin,Catalog.opt,decide_eq_true_eq]
    split_ifs <;> rfl
  · intro κ ix t eq ht
    apply Single.bySum ht
    · intro κ' l a e ha
      let g := ix ∘ l
      apply ((hc.left.pull g).pair (((minTicks hc.left hn).pull g).pair
        ((tick_add (hc.level.pull g) ha).pair (PT.const ha.input [false])))).eq
      intro i
      simp only [g,Function.comp_apply,place,Cuts.addressCut,Cuts.addressSide,Cuts.physicalCut,eq,
        e,Cuts.ref,Cuts.levelAt,Catalog.fin,Catalog.opt]
    · intro κ' l a e ha
      let g := ix ∘ l
      have side := (hb.pull g).fixedMap Catalog.fin_inj
        (fun j => Catalog.opt flag (Cuts.gridSide (PatternRoles.paddedColors.symm j)))
      apply ((hc.left.pull g).pair (((minTicks hc.left hn).pull g).pair
        ((tick_add (hc.level.pull g) ha.left).pair side))).eq
      intro i
      simp only [g,Function.comp_apply,place,Cuts.addressCut,Cuts.addressSide,Cuts.physicalCut,eq,
        e,Cuts.ref,Cuts.levelAt,Catalog.fin]

end IntervalSums.Machine.Gate
