/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPSlot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Generating compressed source data with binary offsets -/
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

open Upper.Uniform Upper.ShortHeader

variable {t : (i : ι) → Tag (m i)} {f : ι → ℕ} {l r v : ι → ℚ}
    {w : (i : ι) → Code (n i) (m i) (M i)} {z : (i : ι) → Stub (n i) (m i)}

def short {n m M : ℕ} (u : Code n m M) :=
  Frame.encode ((GramLP.stubs n m).code (recorded u))
    (Frame.encode (field u.2.2.2.1.val) (field u.2.2.2.2.val))

theorem short_inj {n m M : ℕ} : Function.Injective (short (n := n) (m := m) (M := M)) := by
  intro a b eq
  obtain ⟨hl,hr⟩ := Words.Lists.Input.frame_inj eq
  obtain ⟨h₁,h₂⟩ := Words.Lists.Input.frame_inj hr
  have he := (GramLP.stubs n m).inj hl
  obtain ⟨g₁,g⟩ := Prod.mk.inj he
  obtain ⟨g₂,g₃⟩ := Prod.mk.inj g
  exact Prod.ext g₁ (Prod.ext g₂ (Prod.ext g₃ (Prod.ext (Fin.ext (Path.Counter.field_inj h₁))
    (Fin.ext (Path.Counter.field_inj h₂)))))

theorem short_pt (hw : PT R x (fun i => (GramLP.codes (n i) (m i) (M i)).code (w i))) :
    PT R x (fun i => short (w i)) :=
  (hw.left.pair (hw.right.left.pair hw.right.right.left)).pair
    (hw.right.right.right.left.countNat.pair hw.right.right.right.right.countNat)

theorem mesh_pt (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (ht : PT R x (fun i => (GramLP.tags (m i)).code (t i))) (hf : PT R x (fun i => ticks (f i))) :
    PT R x (fun i => ratField (cellMesh (M i) (t i) (f i))) := by
  have a := (Words.Threshold.tick_sub hm (Catalog.half_pt ht.left)).powTwo.natRat
  have hD := tick_add (tick_add hM ht.left) (b := fun _ => 6) (PT.const hm.input _)
  exact (PT.const hm.input (ratField 1)).maxRat ((Cells.two_pt hf).divRat (a.powRat hD))

theorem mod_pt {a b : ι → ℕ} (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => ticks (b i)))
    (hp : ∀ i, 0 < b i) : PT R x (fun i => ticks (a i % b i)) :=
  (ha.modNat hb.countNat).ticksNat (hb.count_bound.mono (fun i => (Nat.mod_lt _ (hp i)).le))

theorem make_pt {a b c g h : ι → ℕ}
    (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (ht : PT R x (fun i => (GramLP.tags (m i)).code (t i)))
    (ha : PT R x (fun i => ticks (a i))) (hb : PT R x (fun i => ticks (b i)))
    (hc : PT R x (fun i => field (c i))) (hg : PT R x (fun i => field (g i)))
    (hh : PT R x (fun i => field (h i))) :
    PT R x (fun i => short (makeCode (n i) (M i) (t i) (a i) (b i) (c i) (g i) (h i))) := by
  have digit := (((PT.const hn.input (field 5)).mulNat hn).addNat
    (PT.const hn.input (field 1))).tickClog.nextTicks
  have u := mod_pt ha.countNat digit (fun _ => Nat.succ_pos _)
  have f := mod_pt hb.countNat digit (fun _ => Nat.succ_pos _)
  have j := mod_pt hc (PT.const hn.input (ticks 5)) (fun _ => by decide)
  have b := (tick_mul (tick_add (tick_add hM (Catalog.cap_pt hm))
    (b := fun _ => 10) (PT.const hn.input _)) hm.nextTicks).powTwo
  exact (ht.pair ((u.pair f).pair j)).pair ((hg.modNat b).pair (hh.modNat b))

theorem recover_pt
    (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (ht : PT R x (fun i => (GramLP.tags (m i)).code (t i)))
    (hv : PT R x (fun i => ratField (v i))) (hl : PT R x (fun i => ratField (l i)))
    (hr : PT R x (fun i => ratField (r i))) (hf : PT R x (fun i => ticks (f i))) :
    PT R x (fun i => short (sourceCode (n i) (M i) (t i) (v i) (l i) (r i) (f i))) := by
  have h := mesh_pt hm hM ht hf
  have p := Cells.two_pt hf
  have j := (hl.divRat p).floorRat
  have o := j.natRat.mulRat p
  have d := (j.addNat (PT.const hn.input (field 2))).subNat (hv.divRat p).floorRat
  exact make_pt hn hm hM ht (hr.subRat hl).ceilRat.tickClog hf d
    (((hl.subRat o).divRat h).floorRat) (((hr.subRat o).divRat h).floorRat)

theorem endpoint_pt (b : Bool)
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hv : PT R x (fun i => ratField (v i))) (hw : PT R x (fun i => short (w i))) :
    PT R x (fun i => ratField (endpoint (v i) (w i) b)) := by
  have f := hw.left.right.left.right
  have o := (root_pt hv f hw.left.right.right).left
  have h := mesh_pt hm hM hw.left.left f
  cases b
  · exact o.addRat (hw.right.left.natRat.mulRat h)
  exact o.addRat (hw.right.right.natRat.mulRat h)

end IntervalSums.Machine.Gate
