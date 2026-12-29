/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateRows
public import Mathlib.Data.Finset.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Request sets from sorted lists padded with a sentinel
-/
namespace IntervalSums.Enumerate.Keys
open Finset ListCode

variable {P s b : ℕ}

abbrev Key (P s : ℕ) := {K : Finset (Fin P) // K.card ≤ s}

def decode (w : Lists s (P+1)) : Key P s :=
  ⟨univ.filter (fun i => ∃ j, (w.val j).val = i.val),by
    let f (i : Fin P) : Fin (P+1) := i.castSucc
    have hi : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun x : Fin (P+1) => x.val) e)
    rw [← card_image_of_injective _ hi]
    apply le_trans _ (card_image_le.trans (card_univ.trans (Fintype.card_fin s)).le :
      (univ.image w.val).card ≤ s)
    apply card_le_card
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj⟩ := (mem_filter.mp ht).2
    exact mem_image.mpr ⟨j,mem_univ _,Fin.ext hj⟩⟩

theorem complete (K : Key P s) :
    ∃ w : Lists s (P+1), decode w = K := by
  let e := K.val.orderEmbOfFin rfl
  let f (j : Fin s) : Fin (P+1) :=
    if h : j.val < K.val.card then (e ⟨j.val,h⟩).castSucc else Fin.last P
  have hm : Monotone f := by
    intro i j hij
    unfold f
    split_ifs with hi hj hj
    · exact Fin.castSucc_le_castSucc_iff.mpr (e.monotone hij)
    · exact Fin.le_last _
    · exact (hi (lt_of_le_of_lt hij hj)).elim
    exact le_rfl
  refine ⟨⟨f,hm⟩,Subtype.ext ?_⟩
  ext i
  simp only [decode,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    unfold f at hj
    split at hj
    · next h =>
      have he : e ⟨j.val,h⟩ = i := Fin.ext hj
      rw [← he]
      exact K.val.orderEmbOfFin_mem rfl _
    exact (i.isLt.ne hj.symm).elim
  intro hi
  have he : i ∈ Set.range e := by rw [show Set.range e = ↑K.val from range_orderEmbOfFin _ _]; exact hi
  obtain ⟨j,rfl⟩ := he
  refine ⟨⟨j.val,j.isLt.trans_le K.property⟩,?_⟩
  simp only [f,dif_pos j.isLt]
  rfl

def alphabet (P s : ℕ) : Fintype (Key P s) :=
  Fintype.ofList ((rows (P+1) s).entries.map decode) (fun K => by
    obtain ⟨w,hw⟩ := complete K
    exact List.mem_map.mpr ⟨w,(rows (P+1) s).listed w,hw⟩)

theorem candidates (hs : P+1 ≤ s*2^b) :
    (rows (P+1) s).entries.length ≤ 2^(s+s+b*s) := by
  rw [Enumeration.length]
  exact ListCode.card_le s hs

end IntervalSums.Enumerate.Keys
