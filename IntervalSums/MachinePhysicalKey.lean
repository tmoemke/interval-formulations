/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramProbe
public import IntervalSums.GramEnumerateRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Names of the physical records -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096


variable {P R T a D d f s b U : ℕ} {c : Anchor.Cell}

def leaf (v : LeafName P D f) :=
  Frame.encode v.path (Frame.encode (ticks v.first) (Frame.encode (ticks v.n) [v.fine]))

theorem leaf_inj : Function.Injective (leaf (P := P) (D := D) (f := f)) := by
  intro u v h
  obtain ⟨hl,hr⟩ := Words.Lists.Input.frame_inj h
  obtain ⟨hl',hr⟩ := Words.Lists.Input.frame_inj hr
  obtain ⟨hn,hf⟩ := Words.Lists.Input.frame_inj hr
  exact LeafName.ext hl (by simpa using hf)
    (by simpa [ticks] using congrArg List.length hl') (by simpa [ticks] using congrArg List.length hn)

def mask (K : Finset (Fin P)) := vec (fun _ z => [z]) (fun i : Fin P => decide (i ∈ K))

theorem mask_inj : Function.Injective (mask (P := P)) := by
  intro K L h
  have he := vec_inj (fun _ => (show Function.Injective (fun z : Bool => [z]) by intro x y; simp)) h
  ext j
  simpa using congrFun he j

def entries (v : Batch.Budget.Entry P R T) :=
  vec (fun _ => vec (fun _ => Probes.query)) (fun i j t => v ((i,j),t))

theorem entries_inj : Function.Injective (entries (P := P) (R := R) (T := T)) := by
  intro u v h
  have he := vec_inj (fun _ => vec_inj (fun _ => Probes.query_inj)) h
  funext z
  exact congrFun (congrFun (congrFun he z.1.1) z.1.2) z.2

def names (K : Finset (Fin P)) (v : K → LeafName P D f) :=
  vec (fun _ => opt leaf) (fun j => if h : j ∈ K then some (v ⟨j,h⟩) else none)

theorem names_inj (K : Finset (Fin P)) :
    Function.Injective (names (D := D) (f := f) K) := by
  intro u v h
  have he := vec_inj (fun _ => opt_inj leaf_inj) h
  funext j
  simpa [j.property] using congrFun he j.val

def row (v : Slice.Row a D d f c s b U) :=
  Frame.encode (mask v.1.val) (Frame.encode (names ((perfect a).kept v.1.val) v.2.1.val)
    (entries v.2.2.val))

theorem row_inj : Function.Injective
    (row (a := a) (D := D) (d := d) (f := f) (c := c) (s := s) (b := b) (U := U)) := by
  rintro ⟨k,v,w⟩ ⟨l,u,z⟩ h
  obtain ⟨hm,h⟩ := Words.Lists.Input.frame_inj h
  have he : k = l := Subtype.ext (mask_inj hm)
  subst l
  obtain ⟨hl,hr⟩ := Words.Lists.Input.frame_inj h
  have hv : v = u := Subtype.ext (names_inj _ hl)
  have hw : w = z := Subtype.ext (entries_inj hr)
  rw [hv,hw]
end
end IntervalSums.Machine.Physical
