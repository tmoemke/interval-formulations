/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPPlace
public import IntervalSums.MachineLPRole
public import IntervalSums.MachineGramCoords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # At a physical address, pass a row of coordinates to a separated query -/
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

theorem Coords.fromRequest [∀ i, Fintype (I i)] {w : ι → Bool}
    {p : (i : ι) → GramLP.Request (S i) (A i) (I i) (Z i) (n i)}
    (hp : PT R x (fun i => (p i).input)) (hw : PT R x (fun i => [w i])) :
    Coords R x (fun i => (p i).d.coords (p i).ε (p i).qs (w i)) :=
  ⟨fun ix _ _ _ hy hh ht => GramLP.coordinate (hy.comp (hp.pull ix)) (hy.comp (hw.pull ix))
    hh.countNat ht.countNat⟩

theorem atAddress_pt {q : (i : ι) → Position.MakeQuery (m i)}
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hv : PT R x (fun i => (label) i (v i)))
    (hl : PT R x (fun i => pairKey Catalog.fin Catalog.fin (l i))) (hT : Coords R x T)
    (hq : ∀ {κ : Type} (ix : κ → ι) (F : κ → ℕ → ℚ) (a : κ → ℚ),
      Coordinates (R ∘ ix) (x ∘ ix) F → PT (R ∘ ix) (x ∘ ix) (fun i => ratField (a i)) →
      Checked (R ∘ ix) (x ∘ ix) (fun i => q (ix i) (F i) (a i))) :
    Ready R x (label) (fun i => Position.atAddress (T i) (v i) (l i) (q i)) := by
  apply Ready.byOption (address_pt hm hl.right hl.left)
  · intro κ ix eq
    simp only [Position.atAddress,eq]
    have test := hq ix (fun _ _ => 0) (fun _ => 0)
      (fun _ _ _ h _ => PT.const h.input (ratField 0)) (PT.const (hn.input.pull ix) _)
    exact Ready.fixed test.miss.boolRat
  · intro κ ix p eq hp
    simp only [Position.atAddress,eq]
    have loc := place_pt (hn.pull ix) (node (hv.pull ix)) hp.left hp.right
    unfold place at loc
    have hu := loc.right.right.left
    have f := (hT.pull ix).run id _ _ _ (PT.id loc.input) hu loc.left
    exact single_pt (hn.pull ix) (hH.pull ix) (hm.pull ix) (hv.pull ix) hp.left hp.right
      (hq ix _ _ (fun j y t hy ht => (hT.pull ix).run j y _ t hy (hy.comp (hu.pull j)) ht) f)

end IntervalSums.Machine.Gate
