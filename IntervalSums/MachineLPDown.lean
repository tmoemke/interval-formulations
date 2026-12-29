/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Finite control of the downward and grid tests -/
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

structure Checked (R : ι → ℕ) (x : ι → Tape) (a : (i : ι) → ShortHeader.Query (m i)) : Prop where
  miss : PT R x (fun i => [(a i).missing])
  source : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (tag : (i : κ) → ShortHeader.Tag (m (ix i))),
    PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => (GramLP.tags (m (ix i))).code (tag i)) →
    Range (R ∘ ix) y (fun i => (a (ix i)).source (tag i))
  target : Range R x (fun i => (a i).target)

theorem Checked.pull {κ : Type} (ha : Checked R x a) (ix : κ → ι) :
    Checked (R ∘ ix) (x ∘ ix) (fun i => a (ix i)) :=
  ⟨ha.miss.pull ix,fun j => ha.source (ix ∘ j),ha.target.pull ix⟩

theorem Checked.atTag {tag : (i : ι) → ShortHeader.Tag (m i)} (ha : Checked R x a)
    (ht : PT R x (fun i => (GramLP.tags (m i)).code (tag i))) :
    Range R x (fun i => (a i).source (tag i)) :=
  ha.source id x tag (PT.id ht.input) ht

theorem minTicks {l r : ι → ℕ} (h : PT R x (fun i => ticks (l i)))
    (g : PT R x (fun i => ticks (r i))) : PT R x (fun i => ticks (min (l i) (r i))) :=
  (h.countNat.minNat g.countNat).ticksNat (h.count_bound.mono (fun _ => min_le_left _ _))

variable {t : (i : ι) → Fin (m i+1)}

theorem above (hm : PT R x (fun i => ticks (m i))) (ht : PT R x (fun i => Catalog.fin (t i))) :
    PT R x (fun i => Catalog.fin (PairRead.heightTag (t i))) :=
  tick_add (tick_mul (a := fun _ => 2) (PT.const hm.input _) (Catalog.cap_pt hm)) ht

theorem down
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hu : PT R x (fun i => ticks (u i)))
    (hl : PT R x (fun i => ticks (C i).lo)) (hb : PT R x (fun i => Catalog.fin (b i)))
    (hd : PT R x (fun i => Catalog.fin (d i))) (ht : PT R x (fun i => Catalog.fin (t i)))
    (ha : Checked R x a) :
    Ready R x (label) (fun i => PairRead.downTest (C i) (u i) (b i) (d i) (t i)
      (a i).missing (a i).source (a i).target) := by
  have cmp := (hb.countNat.ltNat (b := fun _ => 3) (PT.const hn.input _)).decAnd
    (ht.countNat.decNatLe (Words.Threshold.tick_sub hm (Catalog.half_pt hd)).countNat)
  have tag := ha.atTag (tag := fun i => PairRead.downTag (b i) (d i) (t i))
    (hd.pair ((above hm ht).pair
      (hb.fixedMap Catalog.fin_inj (fun j => ticks (j.val % 4)))))
  exact Ready.choose cmp (pair hn hH (t := fun i => PairRead.cut (C i) (n i))
    (minTicks hl hn) (tick_add hu ht)
    (hb.fixedMap Catalog.fin_inj (fun j => Catalog.opt flag (PairRead.downSide j)))
    ha.miss tag ha.target) (Ready.fixed ha.miss.boolRat)

theorem grid
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hu : PT R x (fun i => ticks (u i)))
    (hl : PT R x (fun i => ticks (C i).lo)) (hb : PT R x (fun i => Catalog.fin (b i)))
    (hd : PT R x (fun i => Catalog.fin (d i))) (ht : PT R x (fun i => Catalog.fin (t i)))
    (ha : Checked R x a) :
    Ready R x (label) (fun i => PairRead.gridTest (C i) (u i) (b i) (d i) (t i)
      (a i).missing (a i).source (a i).target) := by
  have tag := ha.atTag (tag := fun i => PairRead.gridTag (d i) (t i) (PatternRoles.paddedColors.symm (b i)).2)
    (hd.pair ((above hm ht).pair (hb.fixedMap Catalog.fin_inj
      (fun j => Catalog.fin (if (PatternRoles.paddedColors.symm j).2 then (1 : Fin 4) else 0)))))
  exact pair hn hH (t := fun i => PairRead.cut (C i) (n i)) (minTicks hl hn) (tick_add hu ht)
    (hb.fixedMap Catalog.fin_inj (fun j => Catalog.opt flag (Cuts.gridSide (PatternRoles.paddedColors.symm j))))
    ha.miss ha.target tag

end IntervalSums.Machine.Gate
