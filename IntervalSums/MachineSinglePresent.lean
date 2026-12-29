/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleName

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Visiting the selected entries of a sparse vector -/
namespace IntervalSums.Machine.Single.Names
open Words.Dimensions Words.Threshold Comparison.Pivot.Band
open Anchor.Subdivision.Slice Anchor.Subdivision.Slice.Rational

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n a D d f k l r : ι → ℕ} {x : ι → Tape}
    {S : ι → Finset ℚ} {w : ι → ℚ} {c : ι → Rational.Cell}
    {e : (i : ι) → LeafName (n i) (D i) (f i)}
    {j : (i : ι) → Fin (perfect (a i)).size}
    {v : (i : ι) → Rational.Guess (n i) (S i)}

section
variable {K : (i : ι) → Finset (Fin (n i))} {A : ι → Type} {en : (i : ι) → A i → Tape}
    {u : (i : ι) → ↥(K i) → A i}

def atKey {n : ℕ} (K : Finset (Fin n)) (j : Fin n) : List ↥K :=
  if h : j ∈ K then [⟨j,h⟩] else []

def present {n : ℕ} (K : Finset (Fin n)) := (List.finRange n).flatMap (atKey K)

theorem mem_present {n : ℕ} {K : Finset (Fin n)} (j : ↥K) : j ∈ present K :=
  List.mem_flatMap.mpr ⟨j.val,List.mem_finRange _,by simp [atKey,j.property]⟩

def book {n : ℕ} {K : Finset (Fin n)} (f : ↥K → Tape) :=
  table (fun j => Frame.encode (ticks j.val.val) (f j)) (present K)

def rowsOf {n : ℕ} {K : Finset (Fin n)} {A : Type} (en : A → Tape) (u : ↥K → A) :=
  Catalog.vec (fun _ => Catalog.opt en) (fun j => if h : j ∈ K then some (u ⟨j,h⟩) else none)

theorem book_pt (h : PT R x (fun i => rowsOf (en i) (u i))) :
    PT R x (fun i => book (fun j => en i (u i j))) := by
  unfold rowsOf Catalog.vec at h
  have hn := h.size.eq (z := fun i => ticks (n i)) (by simp)
  have hn' := hn.finRows
  let ix := fun j : Catalog.Axis n => j.1
  let k := Catalog.atAxis n
  have y := hn'.localInput
  have hv := y.right.comp (h.pull ix)
  have hv' := hv.finIndex (v := k) y.left
  unfold book present
  apply hn'.bindRows (fun i => atKey (K i))
  apply hv'.byOption
  · intro κ l he
    exact (PT.const (y.input.pull l) []).eq (by
      intro i
      have hh := he i
      dsimp only [ix,k,Catalog.atAxis,Function.comp_apply] at *
      split at hh
      · contradiction
      · rename_i hnot
        unfold atKey
        rw [dif_neg hnot,table_nil])
  · intro κ l v he hw
    exact ((y.left.pull l).pair hw).pair (PT.const hw.input []) |>.eq (by
      intro i
      have hh := he i
      dsimp only [ix,k,Catalog.atAxis,Function.comp_apply] at *
      split at hh
      · rename_i hm
        unfold atKey
        rw [dif_pos hm,table_cons,table_nil,← Option.some.inj hh]
        rfl
      · contradiction)

variable {name : (i : ι) → ↥(K i) → Tape}

theorem every (h : PT R x (fun i => book (name i))) (p : (i : ι) → ↥(K i) → Prop)
    (test : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : (i : κ) → ↥(K (ix i))),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => ticks (j i).val.val) →
      PT (R ∘ ix) y (fun i => name (ix i) (j i)) →
      TestsPT (R ∘ ix) y (fun i => p (ix i) (j i))) :
    TestsPT R x (fun i => ∀ j, p i j) := by
  let l := fun i => present (K i)
  let ix := fun j : StepIndex l => j.1
  unfold book at h
  have y := h.localInput
  have r := test ix _ (record l) y.right y.left.left y.left.right
  exact (h.everyRows p r).iffBit
    (fun _ => ⟨fun f j => f j (mem_present _),fun f j _ => f j⟩)

end

variable {K : (i : ι) → Finset (Fin (n i))}
    {E : (i : ι) → ↥(K i) → LeafName (n i) (D i) (f i)}

def siteSet {n D f : ℕ} {K : Finset (Fin n)} (c : Rational.Cell)
    (E : ↥K → LeafName n D f) := Finset.univ.biUnion (fun j => endpoints c (E j).path)

theorem siteSet_eq {n D f : ℕ} {K : Finset (Fin n)} (c : Rational.Cell)
    (E : ↥K → LeafName n D f) :
    ((present K).flatMap (fun j => points c (E j).path)).toFinset = siteSet c E := by
  ext z
  simp only [siteSet,Finset.mem_biUnion,Finset.mem_univ,true_and,List.mem_toFinset,
    List.mem_flatMap,mem_present,← points_eq]

theorem sites_pt (hc : PT R x (fun i => Cells.code (c i)))
    (he : PT R x (fun i => book (fun j => Physical.leaf (E i j))))
    (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table ratField ((siteSet (c i) (E i)).sort (· ≤ ·))) := by
  let l := fun i => present (K i)
  let ix := fun j : StepIndex l => j.1
  unfold book at he
  have y := he.localInput
  have t := endpoints_pt (y.right.comp (hc.pull ix)) y.left.right (hb.pull ix)
  have z := he.bindRows (f := fun _ => ratField)
    (fun i j => points (c i) (E i j).path) t
  exact z.orderedRat.eq (by intro i; simp only [Scale.Rational.ordered,siteSet_eq])

end IntervalSums.Machine.Single.Names
