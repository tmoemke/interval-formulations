/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateDescriptor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating the exact physical descriptor alphabet

For a fixed request, enumerate padded shape tapes and offsets.
Failed proposals and repeated names are discarded. The prefilter
candidate count has the same bound as the abstract encoding.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band

variable {a D d f u b z : ℕ} (c : Cell) (K : Key a)

def codes (a D u b : ℕ) : Enumeration (Code a D u b) :=
  let v := Enumeration.fins (D^4)
  (Enumeration.pi (fun _ : Fin (Description.lengthBound a u b) => Enumeration.bools)).prod
    (Enumeration.pi (fun _ : Fin u => (v.prod v).option))

def cost (a u b : ℕ) := 1 + Description.lengthBound a u b*3 + (1+u*6) + 1

theorem bounded (a u b : ℕ) (hD : 0 < D) : (codes a D u b).Bounded (cost a u b) := by
  have he := Enumeration.Bounded.fins (pow_pos hD 4)
  exact (Enumeration.Bounded.pi (fun _ : Fin (Description.lengthBound a u b) =>
    Enumeration.Bounded.bools)).prod
    (Enumeration.Bounded.pi (fun _ : Fin u => (he.prod he).option))

theorem code_count (a u b : ℕ) (hu : 0 < u) (hz : D ≤ 2^z) :
    (codes a D u b).entries.length ≤ 2 ^ Description.bits a u b z := by
  rw [Enumeration.length]
  let g : Code a D u b → Description.Target a u D b := fun p =>
    (p.1,((fun _ => false),(fun _ => ⟨0,Nat.two_pow_pos b⟩)),p.2)
  have hg : Function.Injective g := by
    intro x y h
    have he := congrArg Prod.fst h
    have ho := congrArg (fun p => p.2.2) h
    exact Prod.ext he ho
  exact (Fintype.card_le_of_injective g hg).trans (Description.target_card _ _ hu hz)

theorem code_visits (a u b : ℕ) (hu : 0 < u) (hD : 0 < D) (hz : D ≤ 2^z) :
    (codes a D u b).visits ≤ cost a u b * 2 ^ Description.bits a u b z :=
  (bounded a u b hD).cost.trans (Nat.mul_le_mul_left _ (code_count a u b hu hz))

def equality (D d f : ℕ) : DecidableEq (Data a D d f c K) :=
  letI := keptFintype (perfect a) K
  fun x y => decidable_of_iff (∀ i, x.val i = y.val i)
    (funext_iff.symm.trans Subtype.ext_iff.symm)

def items (D d f u b : ℕ) : List (Data a D d f c K) :=
  (codes a D u b).entries.filterMap (decode c K d f)

theorem items_complete (hs : ((perfect a).kept K).card ≤ u) (hu : 0 < u)
    (hD : 0 < D) (hb : 2^a ≤ u*2^b) (e : Data a D d f c K) :
    e ∈ items c K D d f u b := by
  obtain ⟨w,hw⟩ := complete c K hs hu hD hb e
  exact List.mem_filterMap.mpr ⟨w,(codes a D u b).listed w,hw⟩

def alphabet (D d f u b : ℕ) (hs : ((perfect a).kept K).card ≤ u) (hu : 0 < u)
    (hD : 0 < D) (hb : 2^a ≤ u*2^b) : Fintype (Data a D d f c K) :=
  letI := equality c K D d f
  Fintype.ofList (items c K D d f u b) (items_complete c K hs hu hD hb)

def full (D d f : ℕ) (hD : 0 < D) : Fintype (Data a D d f c K) :=
  alphabet c K D d f (2^a) 0 ((card_le_univ _).trans
    (by rw [Fintype.card_fin,perfect_size]; exact Nat.sub_le ..))
    (Nat.two_pow_pos a) hD (by simp)

theorem full_count (a : ℕ) (hz : D ≤ 2^z) :
    (codes a D (2^a) 0).entries.length ≤ 2 ^ (2^a * (38 + 8*z)) := by
  apply (code_count _ _ _ (Nat.two_pow_pos a) hz).trans_eq
  rw [Description.bits,Nat.sqrt_eq]
  congr 1
  ring

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
