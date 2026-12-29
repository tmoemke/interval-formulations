/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateShape
public import IntervalSums.GramEnumerateRules
public import IntervalSums.GramEnumerateOrder
public import IntervalSums.GramEnumerateLeaf

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact decoding of physical descriptors

The tape supplies the pruned left and right tree. The retained
mark order indexes their leaf paths and the offset table. A final
local test rejects malformed encodings and checks physical ordering.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Code (a D u b : ℕ) := Description.Tape a u b × (Fin u → Offset D)
abbrev Key (a : ℕ) := Finset (Fin (perfect a).size)
abbrev Name (a D f : ℕ) := LeafName (perfect a).size D f
abbrev Names (a D f : ℕ) (K : Key a) := ↥((perfect a).kept K) → Name a D f
abbrev Data (a D d f : ℕ) (c : Cell) (K : Key a) :=
  (Witness.header a D d f c.real).Data a (x := perfect a) K

variable {a D d f u b : ℕ} (c : Cell) (K : Key a)

def valid (d : ℕ) (l r : Shape) (v : Names a D f K) : Prop :=
  Shape.Valid a (retained (perfect a) K).card D l r ∧
  matchesList K (forestPaths l r) (fun i => (v i).path) ∧
  (∀ i, (v i).first ≤ (perfect a).orderAt 0 i.val ∧
    (perfect a).orderAt 0 i.val < (v i).first + (v i).n) ∧
  ∀ i j, compatible d c (v i) (v j)

instance (d : ℕ) (l r : Shape) (v : Names a D f K) : Decidable (valid c K d l r v) := by
  letI := keptFintype (perfect a) K
  unfold valid
  infer_instance

def make (l r : Shape) (v : Names a D f K) (h : valid c K d l r v) : Data a D d f c K := by
  refine ⟨v,?_,h.2.2.1,fun i j => (compatible_eq d c (v i) (v j)).mp (h.2.2.2 i j)⟩
  have ht := h.1
  rw [retained_eq] at ht
  have hp : (forestPaths l r).length = ((perfect a).kept K).card := by
    simpa [forestPaths,Shape.paths_length] using ht.1
  exact ⟨⟨l,r,ht.1,⟨ht.2.1,ht.2.2.1⟩,ht.2.2.2,
    ⟨fun _ => ⟨0,Nat.two_pow_pos a⟩,monotone_const⟩,fun _ => none⟩,
    (matches_iff K LeafName.path v hp).mp h.2.1⟩

def assign (f : ℕ) (l r : Shape) (o : Fin u → Offset D) : Names a D f K :=
  let p := forestPaths l r
  fun i =>
    let j := ordinal K i
    unpack (perfect a).size D f ((perfect a).orderAt 0 i.val)
      (p[j]?.getD []) (if h : j < u then o ⟨j,h⟩ else none)

def decode (d f : ℕ) (w : Code a D u b) : Option (Data a D d f c K) :=
  match Description.parse w.1 with
  | none => none
  | some (l,r) =>
    let v := assign K f l r w.2
    if h : valid c K d l r v then some (make c K l r v h) else none

theorem data_valid (e : Data a D d f c K) (x : Description a ((perfect a).kept K).card D)
    (hx : forestPaths x.left x.right = pathsOf LeafName.path K e.val) :
    valid c K d x.left x.right e.val := by
  refine ⟨?_,?_,e.property.2.1,fun i j => (compatible_eq d c _ _).mpr (e.property.2.2 i j)⟩
  · rw [retained_eq]
    exact ⟨x.marked,x.pruned.1,x.pruned.2,x.deep⟩
  exact (matches_iff K LeafName.path e.val (by simp [hx,pathsOf])).mpr hx

theorem assign_complete (e : Data a D d f c K) (l r : Shape) (h : valid c K d l r e.val)
    (hs : ((perfect a).kept K).card ≤ u) :
    ∃ o : Fin u → Offset D, assign K f l r o = e.val := by
  let o (j : Fin u) : Offset D :=
    if hj : j.val < ((perfect a).kept K).card then
      let i := inOrder K ⟨j.val,hj⟩
      offsets ((perfect a).orderAt 0 i.val) (e.val i)
    else none
  refine ⟨o,funext fun i => ?_⟩
  have hp := h.2.1 i
  have hi := (ordinal_lt K i).trans_le hs
  simp only [assign,hp,Option.getD_some,dif_pos hi]
  obtain ⟨j,rfl⟩ := (inOrder K).surjective i
  have he : o ⟨ordinal K (inOrder K j),hi⟩ =
      offsets ((perfect a).orderAt 0 (inOrder K j).val) (e.val (inOrder K j)) := by
    have hu : (⟨ordinal K (inOrder K j),hi⟩ : Fin u) = ⟨j.val,j.isLt.trans_le hs⟩ :=
      Fin.ext (ordinal_eq K j)
    rw [hu]
    simp only [o,dif_pos j.isLt]
  rw [he]
  exact unpack_eq _ (h.2.2.1 _)

theorem complete (hs : ((perfect a).kept K).card ≤ u) (hu : 0 < u)
    (hD : 0 < D) (hb : 2^a ≤ u*2^b) (e : Data a D d f c K) :
    ∃ w : Code a D u b, decode c K d f w = some e := by
  obtain ⟨x,hx⟩ := e.property.1
  obtain ⟨t,ht⟩ := Description.parse_complete x hs hu hD hb
  have hv := data_valid c K e x hx
  obtain ⟨o,ho⟩ := assign_complete c K e _ _ hv hs
  refine ⟨(t,o),?_⟩
  simp only [decode,ht,ho,dif_pos hv]
  rfl

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
