/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleTranscript
public import IntervalSums.MachineSingleRowBound
public import IntervalSums.MachineSingleRestore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The complete transcript readers for frame columns and smaller address tags -/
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

open Comparison.Pivot.Band Anchor.Subdivision
open Words.Dimensions Words.Threshold

variable {a h l o N d f s b U : ι → ℕ} {r : (i : ι) → Fin (n i+1)}
    {p : (i : ι) → BlockPlan (n i)} {c : ι → Slice.Rational.Cell} {T : ι → ℕ → ℚ}
    {u : (i : ι) → Slice.Marking (a i) (N i) (d i) (f i)}
    {v : (i : ι) → Slice.Row (a i) (N i) (d i) (f i) (c i).real (s i) (b i) (U i)}
    {pos : ∀ i, 0 < U i} {t : (i : ι) → Comparison.Seed (U i) (pos i)}

theorem Ready.transcript (hk : PT R x (fun i => ticks (k i)))
    (hr : PT R x (fun i => ticks (r i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hl : PT R x (fun i => ticks (l i))) (ho : PT R x (fun i => field (o i)))
    (hT : Coordinates R x T) (ha : PT R x (fun i => ticks (a i)))
    (hD : PT R x (fun i => ticks (N i))) (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hU : PT R x (fun i => ticks (U i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hu : PT R x (fun i => Physical.row (v i)))
    (ht : PT R x (fun i => (GramLP.seeds (U i) (pos i)).code (t i)))
    (hpow : Bound R (fun i => 2^a i)) (hdepth : Bound R (fun i => 2^(f i+1)))
    (hrow : Bound R (fun i => Fintype.card (Slice.Rational.Transcript.Lists (c i) (v i)))) :
    Ready R x (label) (fun i => Slice.Rational.Transcript.reader (c i) (v i) (t i)
      (T i) (r i) (h i) (l i) (o i)) := by
  have z := Names.transcriptSites hc (Names.kept_pt hu) hdepth
  exact Ready.batch hk hr hh hl ho ha (perfect_pt ha hpow) (Names.site_size z) hrow
    (Names.transcriptReads hT ha hD hd hf hU hc hu ht z hpow hdepth)

theorem Ready.reader (hk : PT R x (fun i => ticks (k i)))
    (hH : PT R x (fun i => ticks (H i))) (hcut : PT R x (fun i => ticks (p i).cut.val))
    (hheight : PT R x (fun i => ticks (p i).height))
    (hside : PT R x (fun i => choice (p i).side))
    (hT : Coordinates R x T) (ha : PT R x (fun i => ticks (a i)))
    (hD : PT R x (fun i => ticks (N i))) (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hU : PT R x (fun i => ticks (U i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hu : PT R x (fun i => Physical.row (v i)))
    (ht : PT R x (fun i => (GramLP.seeds (U i) (pos i)).code (t i)))
    (hpow : Bound R (fun i => 2^a i)) (hdepth : Bound R (fun i => 2^(f i+1)))
    (hrow : Bound R (fun i => Fintype.card (Slice.Rational.Transcript.Lists (c i) (v i)))) :
    Ready R x (label) (fun i => (p i).reader (t i) (T i) (c i) (v i)) := by
  have z := Names.transcriptSites hc (Names.kept_pt hu) hdepth
  exact Ready.combine hk hH hcut hheight hside ha (perfect_pt ha hpow) (Names.site_size z) hrow
    (Names.transcriptReads hT ha hD hd hf hU hc hu ht z hpow hdepth)

end IntervalSums.Machine.Single
