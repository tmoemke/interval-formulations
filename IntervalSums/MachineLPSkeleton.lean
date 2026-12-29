/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPPlace
public import IntervalSums.MachineGramDecode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Projecting the public part of a header -/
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

variable {W : (i : ι) → FullKey (n i) (m i) (M i) 16}
    {U : (i : ι) → Skeleton (n i) (m i) 16}
    {z : (i : ι) → Fin (ExpandedPositions.width 16 (m i))}

theorem header_at (hw : PT R x (fun i => (GramLP.headers (n i) (m i) (M i)).code (W i)))
    (hz : PT R x (fun i => Catalog.fin (z i))) (hd : PT R x (fun i => Catalog.fin (d i))) :
    PT R x (fun i => Catalog.opt (GramLP.codes (n i) (m i) (M i)).code (W i (z i) (d i))) := by
  change PT R x (fun i => Catalog.vec (fun _ => Catalog.vec (fun _ =>
    Catalog.opt (GramLP.codes (n i) (m i) (M i)).code)) (W i)) at hw
  unfold Catalog.vec at hw
  exact (hw.ordPos hz).ordPos hd

theorem skeleton_at (hw : PT R x (fun i => (GramLP.skeletons (n i) (m i)).code (U i)))
    (hz : PT R x (fun i => Catalog.fin (z i))) (hd : PT R x (fun i => Catalog.fin (d i))) :
    PT R x (fun i => Catalog.opt (GramLP.stubs (n i) (m i)).code (U i (z i,d i))) := by
  change PT R x (fun i => Catalog.vec (fun _ => Catalog.vec (fun _ =>
    Catalog.opt (GramLP.stubs (n i) (m i)).code)) (fun l r => U i (l,r))) at hw
  unfold Catalog.vec at hw
  exact (hw.ordPos hz).ordPos hd

theorem stub_pt {c : (i : ι) → Option (ShortHeader.Code (n i) (m i) (M i))}
    (h : PT R x (fun i => Catalog.opt (GramLP.codes (n i) (m i) (M i)).code (c i))) :
    PT R x (fun i => Catalog.opt (GramLP.stubs (n i) (m i)).code ((c i).map stub)) := by
  apply h.byOption
  · intro κ ix eq
    exact (PT.const (h.input.pull ix) [false]).eq (fun i => by rw [Function.comp_apply,eq]; rfl)
  · intro κ ix y eq hy
    exact ((PT.const hy.input [true]).append
      (hy.left.pair (hy.right.left.pair hy.right.right.left))).eq
        (fun i => by rw [Function.comp_apply,eq]; rfl)

theorem skeleton_pt (hm : PT R x (fun i => ticks (m i)))
    (hw : PT R x (fun i => (GramLP.headers (n i) (m i) (M i)).code (W i))) :
    PT R x (fun i => (GramLP.skeletons (n i) (m i)).code (skeleton (W i))) := by
  apply (GramLP.widths hm).writeVec (A := fun i _ => Fin (Full.cap (m i)) → Option (Stub (n i) (m i)))
    (fun i _ => Catalog.vec (fun _ => Catalog.opt (GramLP.stubs (n i) (m i)).code))
    (fun i z d => skeleton (W i) (z,d))
  intro κ ix z y hy hz
  have g := hy.comp (hw.pull ix)
  apply (hy.comp ((Catalog.cap_pt hm).pull ix)).writeVec
    (A := fun j _ => Option (Stub (n (ix j)) (m (ix j))))
    (fun j _ => Catalog.opt (GramLP.stubs (n (ix j)) (m (ix j))).code)
    (fun j d => skeleton (W (ix j)) (z j,d))
  intro κ' l d r hr hd
  exact stub_pt (header_at (hr.comp (g.pull l)) (hr.comp (hz.pull l)) hd)

end IntervalSums.Machine.Gate
