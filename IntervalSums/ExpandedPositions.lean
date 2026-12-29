/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import IntervalSums.JointStorage
public import IntervalSums.GramReadyHeader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One short header at each physical position

A distance fixes the second index in the family. The layer and its
raw role share the first index. Spare indices have a zero reference
and an empty code, so decoding never needs a dummy physical block.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions
open Classical ShortHeader
noncomputable section

variable {m e n P : ℕ}

abbrev width (e m : ℕ) := (4*e)*(m+1)^2

theorem room (e : ℕ) (k : Fin (Full.cap m)) :
    Fintype.card (Fin e × RawRole m k) ≤ width e m := by
  have hk : k.val < 2*(m+1) := k.isLt
  have hh : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  rw [Fintype.card_prod,Fintype.card_fin,width,mul_comm 4 e,mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [RawRole,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,← sq]
  omega

def numbering (e : ℕ) (k : Fin (Full.cap m)) : Fin e × RawRole m k ≃ Fin (Fintype.card (Fin e × RawRole m k)) := by
  simp only [RawRole,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  let g : RawRole m k ≃ Fin ((1+k.val)+((m+1)+(m+1)*(m+1))) :=
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
      finSumFinEquiv)).trans finSumFinEquiv
  exact (Equiv.prodCongr (Equiv.refl _) g).trans finProdFinEquiv

def index (e : ℕ) (k : Fin (Full.cap m)) : Fin e × RawRole m k ↪ Fin (width e m) :=
  (numbering e k).toEmbedding.trans
    ⟨Fin.castLE (room e k),Fin.castLE_injective (room e k)⟩

def position (b : Fin e) (i : Source m) := index e i.1 (b,i.2)

def address (j : Fin (width e m)) (k : Fin (Full.cap m)) : Option (Fin e × Source m) :=
  if h : j.val < Fintype.card (Fin e × RawRole m k) then
    let a := (numbering e k).symm ⟨j.val,h⟩
    some (a.1,⟨k,a.2⟩)
  else none

theorem address_position (b : Fin e) (i : Source m) :
    address (position b i) i.1 = some (b,i) := by
  rw [address,dif_pos (show (position b i).val < Fintype.card (Fin e × RawRole m i.1)
    from (numbering e i.1 (b,i.2)).isLt)]
  change some (((numbering e i.1).symm (numbering e i.1 (b,i.2))).1,
    (⟨i.1,((numbering e i.1).symm (numbering e i.1 (b,i.2))).2⟩ : Source m)) = _
  rw [Equiv.symm_apply_apply]

theorem unused (j : Fin (width e m)) (k : Fin (Full.cap m)) :
    address (e := e) j k = (none : Option (Fin e × Source m)) ↔ ∀ a, index e k a ≠ j := by
  unfold address
  split
  · rename_i h
    refine iff_of_false (by simp) (fun hn => hn ((numbering e k).symm ⟨j.val,h⟩) ?_)
    apply Fin.ext
    change (numbering e k ((numbering e k).symm ⟨j.val,h⟩)).val = _
    rw [Equiv.apply_symm_apply]
  · rename_i h
    refine iff_of_true rfl ?_
    rintro a rfl
    exact h (numbering e k a).isLt

def location (m e : ℕ) : Fin e × Source m ↪ Fin (width e m) × Fin (Full.cap m) :=
  ⟨fun z => (position z.1 z.2,z.2.1),fun u v he => by
    have hh := congrArg (fun x => address (e := e) (m := m) x.1 x.2) he
    simpa only [address_position,Option.some.injEq] using hh⟩

variable (v : Fin e → Source m → ℝ)
    (O : ∀ b i, Option (Occurrence n m (v b i)))

def reference : Option (Fin e × Source m) → ℝ
  | none => 0
  | some (b,i) => v b i

def extend : ∀ z, Option (Occurrence n m (reference v z))
  | none => none
  | some (b,i) => O b i

def read (W : ShortHeader.Family n m P (width e m)) (b : Fin e) (i : Source m) : Option (View m) :=
  (W (position b i) i.1).map (fun w => ShortHeader.decode w (v b i))

/-- The given physical references are used at their own sites.
Unassigned sites and every surplus family slot remain empty. -/
theorem pack_family (P : ℕ) :
    ∃ W : ShortHeader.Family n m P (width e m),
      (∀ b i, read v W b i = (O b i).map (Occurrence.view P)) ∧
      (∀ j k, address (e := e) j k = none → W j k = none) := by
  obtain ⟨W,hw⟩ := ShortHeader.pack_family P
    (fun j k => reference v (address j k)) (fun j k => extend v O (address j k))
  refine ⟨W,?_,?_⟩
  · intro b i
    have h := hw (position b i) i.1
    rw [address_position] at h
    exact h
  · intro j k hj
    have h := hw j k
    rw [hj] at h
    simpa [extend] using h

/-- All valid encodings of the same view give the same physical code. -/
def pack (P : ℕ) : ShortHeader.Family n m P (width e m) :=
  fun j k => ((pack_family v O P).choose j k).map (normalized (reference v (address j k)))

theorem pack_at (P : ℕ) (b : Fin e) (i : Source m) :
    pack v O P (position b i) i.1 =
      (O b i).map (fun a => recover n P (v b i) (a.view P)) := by
  have h := congrArg (Option.map (recover n P (v b i))) ((pack_family v O P).choose_spec.1 b i)
  simpa only [pack,address_position,reference,read,Option.map_map,Function.comp_def,recover_decode]
    using h

theorem decode_pack (P : ℕ) (b : Fin e) (i : Source m) :
    read v (pack v O P) b i = (O b i).map (Occurrence.view P) := by
  rw [read,pack,address_position,Option.map_map]
  simp only [reference,Function.comp_def,normalized_decode]
  exact (pack_family v O P).choose_spec.1 b i

theorem pack_unused (P : ℕ) (j : Fin (width e m)) (k : Fin (Full.cap m))
    (hj : ∀ a, index e k a ≠ j) : pack v O P j k = none := by
  rw [pack,(pack_family v O P).choose_spec.2 j k ((unused j k).mpr hj),Option.map_none]

theorem pack_empty (P : ℕ) (b : Fin e) (i : Source m) :
    pack v O P (position b i) i.1 = none ↔ O b i = none := by
  have h := congrArg (· = none) (decode_pack v O P b i)
  simpa only [read,Option.map_eq_none_iff] using Iff.of_eq h

/-- Reassemble the physical subdivision headers. The fallback is
needed only at cells with no occurrence. -/
def physical (W : ShortHeader.Family n m P (width e m)) (H : Fin e → PhysicalHeaders m)
    (b : Fin e) (i : Source m) :=
  ((read v W b i).map (fun t => t.physical P)).getD (RawRole.header (H b) i.2)

def headers (W : ShortHeader.Family n m P (width e m)) (H : Fin e → PhysicalHeaders m)
    (b : Fin e) : PhysicalHeaders m where
  up k t := physical v W H b ⟨k,.inl t⟩
  verify k t := physical v W H b ⟨k,.inr (.inl t)⟩
  grid k t l := physical v W H b ⟨k,.inr (.inr (t,l))⟩

theorem header_at (W : ShortHeader.Family n m P (width e m))
    (H : Fin e → PhysicalHeaders m) (b : Fin e) (i : Source m) :
    RawRole.header (headers v W H b) i.2 = physical v W H b i := by
  rcases i with ⟨k,t|t|⟨t,l⟩⟩ <;> rfl

theorem header_pack (P : ℕ) (H : Fin e → PhysicalHeaders m) (b : Fin e) (i : Source m) :
    RawRole.header (headers v (pack v O P) H b) i.2 =
      ((O b i).map (fun u => (u.view P).physical P)).getD (RawRole.header (H b) i.2) := by
  rw [header_at,physical,decode_pack]
  cases O b i <;> rfl

/-- The two blocks may coincide. The reference cut may lie in either
block, including a shared boundary. The physical cell fixes the tag
distance and leaves the orientation and relative height free. -/
structure Touching (n : ℕ) (k : Fin (Full.cap m)) (t : ℕ) where
  height : Fin (4 * Full.cap m + 1)
  orientation : Fin 4
  source : Marks.Block
  target : Marks.Block
  source_bound : source.hi ≤ n
  target_bound : target.hi ≤ n
  touch : source.hi+1 = target.lo ∨ target.hi+1 = source.lo ∨ source.lo = target.lo
  inside : (source.lo ≤ t ∧ t ≤ source.hi+1) ∨ (target.lo ≤ t ∧ t ≤ target.hi+1)

namespace Touching

variable {k : Fin (Full.cap m)} {t : ℕ} (a : Touching n k t) (T : ℕ → ℝ)
    (ht : Anchor.Separated T) (hz : 0 ≤ T 0) (hend : T (n+1) ≤ 5*n)

def tag : ShortHeader.Tag m := (k,a.height,a.orientation)

def span := max (T (a.source.hi+1) - T a.source.lo) (T (a.target.hi+1) - T a.target.lo)

/-- For a cut in the source, take the auxiliary interval to start at
the source and have the full common span. This preserves the scale
even when the target is longer than the source. -/
private def inSource (a : Touching n k t) (ht : Anchor.Separated T)
    (hz : 0 ≤ T 0) (hend : T (n+1) ≤ 5*n)
    (hs : a.source.lo ≤ t ∧ t ≤ a.source.hi+1) : Occurrence n m (T t) := by
  have pos (j : ℕ) := hz.trans (ht.strict.monotone (Nat.zero_le j))
  have bound (X : Marks.Block) (h : X.hi ≤ n) : T (X.hi+1) - T X.lo ≤ 5*n :=
    (sub_le_self _ (pos _)).trans ((ht.strict.monotone (Nat.succ_le_succ h)).trans hend)
  refine ⟨a.tag,T a.source.lo,T (a.source.hi+1),T a.source.lo,T a.source.lo + a.span T,
    pos _,ht.strict.monotone (a.source.nonempty.trans (Nat.le_succ _)),
    bound _ a.source_bound,pos _,ht.strict.monotone hs.1,?_,?_,Or.inr (Or.inr rfl)⟩
  · exact (ht.strict.monotone hs.2).trans
      (sub_le_iff_le_add'.mp (le_max_left _ _))
  · rw [add_sub_cancel_left]
    exact max_le (bound _ a.source_bound) (bound _ a.target_bound)

def occurrence (a : Touching n k t) (ht : Anchor.Separated T)
    (hz : 0 ≤ T 0) (hend : T (n+1) ≤ 5*n) : Occurrence n m (T t) :=
  if h : a.source.lo ≤ t ∧ t ≤ a.source.hi+1 then inSource T a ht hz hend h
  else
    let hs := a.inside.resolve_left h
    Occurrence.ofBlocks a.tag T ht hz hend a.source a.target
      a.source_bound a.target_bound a.touch t hs.1 hs.2

theorem view (P : ℕ) :
    ((occurrence T a ht hz hend).view P) =
      absolute P a.tag (T a.source.lo) (T (a.source.hi+1)) (a.span T) := by
  unfold occurrence
  split
  · have hs : T (a.source.hi+1) - T a.source.lo ≤ a.span T := le_max_left _ _
    simp only [Occurrence.view,inSource,add_sub_cancel_left,max_eq_right hs]
  · rfl

end Touching

section Blocks
variable (T : ℕ → ℝ) (ht : Anchor.Separated T) (hz : 0 ≤ T 0) (hend : T (n+1) ≤ 5*n)
    (t : Fin e → Source m → ℕ) (A : ∀ b i, Option (Touching n i.1 (t b i)))

def occurrences (b : Fin e) (i : Source m) : Option (Occurrence n m (T (t b i))) :=
  (A b i).map (fun a => a.occurrence T ht hz hend)

def packBlocks (P : ℕ) : ShortHeader.Family n m P (width e m) :=
  pack (fun b i => T (t b i)) (occurrences T ht hz hend t A) P

theorem decode_blocks (P : ℕ) (b : Fin e) (i : Source m) :
    read (fun b i => T (t b i)) (packBlocks T ht hz hend t A P) b i =
    (A b i).map (fun a => absolute P a.tag (T a.source.lo)
      (T (a.source.hi+1)) (a.span T)) := by
  rw [packBlocks,decode_pack,occurrences]
  cases A b i with
  | none => rfl
  | some a => exact congrArg some (a.view T ht hz hend P)

open Anchor.Subdivision Comparison.Pivot.Band in
/-- The actual header recovered from the packed family is a valid
subdivision header for the source block, at the resolution dictated
by its own distance. -/
theorem witness_at (P : ℕ) (H : Fin e → PhysicalHeaders m)
    (b : Fin e) (i : Source m) (a : Touching n i.1 (t b i)) (ha : A b i = some a) :
    let d := m - i.1.val / 2
    let V := RawRole.header (headers (fun b i => T (t b i))
      (packBlocks T ht hz hend t A P) H b) i.2
    Nonempty (Witness (coords a.source d T) (D P i.1) d V.d V.f
      (perfect d).size (Grid.width (a.span T)) V.c) := by
  dsimp only
  rw [header_at,physical,decode_blocks,ha]
  exact ShortHeader.witness P a.tag a.source T ht
    (hz.trans (ht.strict.monotone (Nat.zero_le _))) (le_max_left _ _)

/-- Independently packed copies of the same source and target
have identical decoded views at arbitrary valid reference cuts. -/
theorem compatible (P : ℕ) (b c : Fin e) (i j : Source m)
    (a : Touching n i.1 (t b i)) (a' : Touching n j.1 (t c j))
    (ha : A b i = some a) (ha' : A c j = some a')
    (htag : a.tag = a'.tag) (hs : a.source = a'.source) (htg : a.target = a'.target) :
    let W := packBlocks T ht hz hend t A P
    let v := fun b i => T (t b i)
    read v W b i = read v W c j := by
  dsimp only
  rw [decode_blocks,decode_blocks,ha,ha']
  simp only [Option.map_some,Touching.span,htag,hs,htg]

/-- A common physical subdivision does not require the two tags to
agree about orientation or relative height. The distance, source
start and common span suffice. -/
theorem physical_compatible (P : ℕ) (H : Fin e → PhysicalHeaders m)
    (b c : Fin e) (i j : Source m) (a : Touching n i.1 (t b i))
    (a' : Touching n j.1 (t c j)) (ha : A b i = some a) (ha' : A c j = some a')
    (hk : i.1 = j.1) (hs : a.source.lo = a'.source.lo) (hg : a.span T = a'.span T) :
    let W := packBlocks T ht hz hend t A P
    let V := headers (fun b i => T (t b i)) W H
    RawRole.header (V b) i.2 = RawRole.header (V c) j.2 := by
  dsimp only
  rw [header_at,header_at,physical,physical,decode_blocks,decode_blocks,ha,ha']
  simp only [Option.map_some,Option.getD_some,View.physical,absolute,Touching.tag,hk,hs,hg]

end Blocks

end
end IntervalSums.Upper.NamedKey.ExpandedPositions
