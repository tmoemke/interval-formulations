/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPSkeleton

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The executable frame plan at a source -/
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

def slot {n : ℕ} {S : Type} (p : SlotData n S) :=
  Frame.encode (ticks p.loc.cut.val) (Frame.encode (ticks p.loc.height)
    (Frame.encode (Catalog.opt flag p.loc.side)
      (Frame.encode (ticks p.d) (Frame.encode (ticks p.f) (Cells.code p.cell)))))

theorem localBits_pt {a : ι → ℕ} (h : PT R x (fun i => ticks (a i))) :
    PT R x (fun i => ticks (Anchor.localBits (a i))) := by
  have g := ((Cells.four_pt h.countNat).natRat.powRat h).floorRat
  exact (g.eq (z := fun i => field (((a i)^4)^(a i)))
    (by intro i; simp only [← Nat.cast_pow,Nat.floor_natCast])).tickClog

theorem root_pt {y : ι → ℚ} {f a : ι → ℕ}
    (hy : PT R x (fun i => ratField (y i))) (hf : PT R x (fun i => ticks (f i)))
    (ha : PT R x (fun i => ticks (a i))) :
    PT R x (fun i => Cells.code (FramePlan.root (y i) (f i) (a i))) := by
  have base := Cells.two_pt hf
  have r := ((hy.divRat base).floorRat.addNat ha.countNat).subNat (PT.const hy.input (field 2))
  exact (r.natRat.mulRat base).pair (Cells.two_pt hf.nextTicks)

variable {W : (i : ι) → Skeleton (n i) (m i) 16}

theorem slot_pt (s : (i : ι) → PhysicalSeeds (m i) (M i))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (hv : PT R x (fun i => (label) i (v i)))
    (hW : PT R x (fun i => (GramLP.skeletons (n i) (m i)).code (W i)))
    (hb : PT R x (fun i => Catalog.fin (b i))) (hj : PT R x (fun i => source (j i)))
    (hT : Coords R x T) :
    PT R x (fun i => slot (FramePlan.coded (T i) (M i) (v i) (W i) (s i) (b i) (j i))) := by
  have hp := place_pt hn (node hv) hb hj
  unfold place at hp
  have ht := hT.run id x _ _ (PT.id hp.input) hp.right.right.left hp.left
  have z := skeleton_at hW (pos_pt hm hb hj) hj.left
  apply z.byOption
  · intro κ ix eq
    have q := PT.const (hn.input.pull ix)
      (Frame.encode (ticks 0) (Frame.encode (ticks 0) (Cells.code (FramePlan.root 0 0 0))))
    exact ((hp.right.left.pull ix).pair ((hp.right.right.left.pull ix).pair
      ((hp.right.right.right.pull ix).pair q))).eq
        (fun i => by simp only [Function.comp_apply,FramePlan.coded,FramePlan.fromKey,eq]; rfl)
  · intro κ ix u eq hu
    have hD := tick_add (tick_add (hM.pull ix) hu.left.left)
      (b := fun _ => 6) (PT.const hu.input _)
    have f := hu.right.left.right
    have q := (localBits_pt hD).pair (f.pair (root_pt (ht.pull ix) f hu.right.right))
    exact ((hp.right.left.pull ix).pair ((hp.right.right.left.pull ix).pair
      ((hp.right.right.right.pull ix).pair q))).eq
        (fun i => by simp only [Function.comp_apply,FramePlan.coded,FramePlan.fromKey,eq]; rfl)

end IntervalSums.Machine.Gate
