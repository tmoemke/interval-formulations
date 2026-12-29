/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleMasks
public import IntervalSums.MachineLPGate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Clipped meshes and the priority between two source choices -/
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

open Words.Dimensions Words.Threshold Upper.NamedKey.GridFit
open TurnRead.Physical.Direct

variable {m M h l f z : ι → ℕ} {t u : (i : ι) → Fin (n i+1)}
    {s v : (i : ι) → Span (n i)} {d : (i : ι) → Fin (Full.cap (m i))}
    {T : ι → ℕ → ℚ} {q : (i : ι) → Fin (2^Full.cap (m i))}

theorem mesh_pt (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => field (M i))) (hd : PT R x (fun i => ticks (d i).val))
    (hf : PT R x (fun i => ticks (f i))) :
    PT R x (fun i => ratField (Raw.mesh (d i) (M i) (f i))) := by
  have b := (tick_sub hm (Catalog.half_pt hd)).countNat.mulNat (upperD hM hd)
  exact Cells.two_pt ((hf.countNat.subNat b).ticksNat
    (hf.count_bound.mono (fun _ => Nat.sub_le _ _)))

theorem boundary_pt {o g y : ι → ℚ} (ho : PT R x (fun i => ratField (o i)))
    (hg : PT R x (fun i => ratField (g i))) (hy : PT R x (fun i => ratField (y i))) :
    PT R x (fun i => ratField (Raw.boundary (o i) (g i) (y i))) :=
  ho.addRat ((((hy.subRat ho).divRat hg).floorRat.natRat).mulRat hg)

theorem cert_pt (hu : PT R x (fun i => ticks (u i).val))
    (hT : Coordinates R x T) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => field (M i))) (hs : PT R x (fun i => span (s i)))
    (hv : PT R x (fun i => span (v i))) (hd : PT R x (fun i => ticks (d i).val)) :
    PT R x (fun i => [Literal.cert (u i) (T i) (M i) (s i) (v i) (d i)]) := by

  have hf := hT.levels hs hv
  unfold span pairKey Catalog.fin at hs
  have hc := hT.root hs.left hf
  unfold Cells.code at hc
  have g := mesh_pt hm hM hd hf
  have p := ((boundary_pt hc.left g (hT.read hs.left)).addRat g).leRat (hT.read (succ hu))
  exact p.decAnd ((hT.read hu).ltRat (boundary_pt hc.left g (hT.read (succ hs.right))))

theorem Ready.priority {J : ι → Type} {e : (i : ι) → J i → Tape}
    {p r : (i : ι) → Test (J i)} {o : ι → Option Bool}
    (hp : Ready R x e p) (hr : Ready R x e r) (ho : PT R x (fun i => choice (o i))) :
    Ready R x e (fun i => Literal.choose (p i) (r i) (o i)) := by
  apply Ready.byOption (o := o) (f := fun _ => flag) ho
  · intro κ ix hei
    simp only [hei,Literal.choose]
    exact (hp.minus.both hr.minus).pull ix
  intro κ ix b hei hb
  simp only [hei]
  apply Ready.select (b := b) hb
  · have eq (z : {i // b i = false}) : b z = false := z.property
    simp only [eq,Literal.choose]
    exact hp.pull (ix ∘ Subtype.val)
  · have eq (z : {i // b i = true}) : b z = true := z.property
    simp only [eq,Literal.choose]
    exact (hp.minus.both hr).pull (ix ∘ Subtype.val)

theorem Ready.choiceTest {o : ι → Option Bool} (b : Bool)
    (hH : PT R x (fun i => ticks (H i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hu : PT R x (fun i => ticks (u i).val))
    (hT : Coordinates R x T) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => field (M i))) (hs : PT R x (fun i => span (s i)))
    (hv : PT R x (fun i => span (v i))) (hq : PT R x (fun i => ticks (q i).val))
    (ho : PT R x (fun i => choice (o i))) :
    Ready R x (label) (fun i => Literal.choiceTest (t i) (h i) (u i) (T i) (M i)
      (s i) (v i) (q i) b (o i)) := by
  have hc := cert_pt (d := fun i => Upper.NamedKey.PatternRoles.singleton (m i))
    hu hT hm hM hs hv (PT.const hm.input (ticks 0))
  have ok := (PT.const hm.input (field 0)).ltNat hm.countNat
  have h₁ := (ok.boolAnd hc).eq (z := fun i => [decide (0 < m i ∧
      Literal.cert (u i) (T i) (M i) (s i) (v i) (Upper.NamedKey.PatternRoles.singleton (m i)))])
    (by intro i; simp)
  have hd := lookup_pt b hH hm hh hq
  have h₂ := cert_pt hu hT hm hM hs hv hd
  exact Ready.priority ((Ready.sameTest ht hh hu).times h₁.testRat)
    ((Ready.neighborTest b hH ht hh hu hm hd).times h₂.boolRat) ho

end IntervalSums.Machine.Single
