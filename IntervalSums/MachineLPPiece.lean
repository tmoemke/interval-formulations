/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPAddress
public import IntervalSums.MachineLPCheck

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling one physical position from an ordinary or a compressed key -/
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
open Upper.Uniform
variable {l : (i : ι) → Location (m i) 16}

variable {w : (i : ι) → Option (ShortHeader.Code (n i) (m i) (M i))}
    {z : (i : ι) → Option (Stub (n i) (m i))}
    {s : (i : ι) → ShortHeader.SeedAt (n i) (m i)}
    {e : (i : ι) → ShortHeader.Replies (n i) (m i)}

theorem ordinary
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hv : PT R x (fun i => (label) i (v i)))
    (hl : PT R x (fun i => pairKey Catalog.fin Catalog.fin (l i)))
    (hw : PT R x (fun i => Catalog.opt (GramLP.codes (n i) (m i) (M i)).code (w i)))
    (hT : Coords R x T) :
    Ready R x (label) (fun i => (Position.ordinary (T i) (v i) (l i) (w i)).read) := by
  apply Ready.byOption hw
  · intro κ ix eq
    simp only [eq]
    apply atAddress_pt (q := fun i f y => ShortHeader.Query.empty (m (ix i)) true)
      (hn.pull ix) (hH.pull ix) (hm.pull ix) (hv.pull ix) (hl.pull ix) (hT.pull ix)
    intro κ' j F y hF hy
    exact empty_pt (PT.const hy.input [true]) _
  · intro κ ix a eq ha
    simp only [eq]
    apply atAddress_pt (q := fun i f y => ShortHeader.Query.exactCode f y (some (a i)))
      (hn.pull ix) (hH.pull ix) (hm.pull ix) (hv.pull ix) (hl.pull ix) (hT.pull ix)
    intro κ' j F y hF hy
    let g := ix ∘ j
    exact exact_pt (F := F) (hn.countNat.pull g) (hm.pull g) (hM.pull g) hy (ha.pull j) hF

theorem compressed
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hv : PT R x (fun i => (label) i (v i)))
    (hl : PT R x (fun i => pairKey Catalog.fin Catalog.fin (l i)))
    (hz : PT R x (fun i => Catalog.opt (GramLP.stubs (n i) (m i)).code (z i)))
    (hu : PT R x (fun i => ticks (scale (n i) (m i))))
    (hs : PT R x (fun i => (GramLP.seeds _ (zero_lt_one.trans (scale_gt (n i) (m i)))).code (s i)))
    (he : PT R x (fun i => bothScripts (e i))) (hT : Coords R x T) :
    Ready R x (label)
      (fun i => (Position.compressed (T i) (M i) (v i) (l i) (z i) (s i) (e i)).read) := by
  apply Ready.byOption hz
  · intro κ ix eq
    simp only [eq]
    apply atAddress_pt (q := fun i f y => ShortHeader.Query.compressed (M (ix i)) f y
      (s (ix i)) (e (ix i)) none)
      (hn.pull ix) (hH.pull ix) (hm.pull ix) (hv.pull ix) (hl.pull ix) (hT.pull ix)
    intro κ' j F y hF hy
    let g := ix ∘ j
    exact empty_pt (both_pt (M := M ∘ g) (v := y) (c := fun _ => none)
      (hn.countNat.pull g) (hu.pull g) (hs.pull g) (he.pull g)
      (fun _ => PT.const hy.input (ratField 0))) _
  · intro κ ix a eq ha
    simp only [eq]
    apply atAddress_pt (q := fun i f y => ShortHeader.Query.compressed (M (ix i)) f y
      (s (ix i)) (e (ix i)) (some (a i)))
      (hn.pull ix) (hH.pull ix) (hm.pull ix) (hv.pull ix) (hl.pull ix) (hT.pull ix)
    intro κ' j F y hF hy
    let g := ix ∘ j
    exact compressed_pt (F := F) (hn.countNat.pull g) (hm.pull g) (hM.pull g) hy
      (ha.pull j) (hu.pull g) (hs.pull g) (he.pull g) hF

end IntervalSums.Machine.Gate
