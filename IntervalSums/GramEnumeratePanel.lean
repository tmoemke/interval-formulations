/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Listing the two-mark panels

The cell path is the only object here of potentially variable length.
Its proposed length is chosen before its bits. A key uses at most two
indices, and only the letters belonging to those indices are expanded.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev LeafCode (n f : ℕ) :=
  (Σ i : Fin (f+2), Fin i.val → Bool) × Fin (n+2) × Fin (n+2) × Bool

variable {n f : ℕ}

def makeName (D : ℕ) (v : LeafCode n f) : LeafName n D f :=
  leaf n D f (List.ofFn v.1.2) v.2.1.val v.2.2.1.val v.2.2.2

theorem makeName_onto (n D f : ℕ) : Function.Surjective (makeName (n := n) (f := f) D) := by
  intro u
  have := u.bound
  refine ⟨(⟨⟨u.path.length,Nat.lt_succ_of_le u.depth⟩,u.path.get⟩,
    ⟨u.first,by omega⟩,⟨u.n,by omega⟩,u.fine),?_⟩
  simp only [makeName,List.ofFn_get,leaf_eq]

def names (n D f : ℕ) : Fintype (LeafName n D f) :=
  ⟨univ.image (makeName D),(fun v => by
    obtain ⟨x,hx⟩ := makeName_onto n D f v
    exact mem_image.mpr ⟨x,mem_univ _,hx⟩)⟩

theorem name_candidates (n f : ℕ) :
    Fintype.card (LeafCode n f) ≤ (f+2)*2^(f+1)*((n+2)*((n+2)*2)) := by
  simp only [LeafCode,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  apply Nat.mul_le_mul_right
  refine (sum_le_card_nsmul _ _ (2^(f+1)) (fun i _ =>
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt))).trans_eq ?_
  rw [card_univ,Fintype.card_fin,smul_eq_mul]

abbrev Answers (a D f t : ℕ) :=
  Σ K : Enumerate.Keys.Key (perfect a).size 2, ↥K.val → Name a D f × Fin t

def panels (a D f t : ℕ) : Fintype (Answers a D f t) := by
  letI := Enumerate.Keys.alphabet (perfect a).size 2
  letI := names (perfect a).size D f
  infer_instance

def panelEq (a D f t : ℕ) : DecidableEq (Answers a D f t) := by
  letI : ∀ K : Enumerate.Keys.Key (perfect a).size 2,
      DecidableEq (↥K.val → Name a D f × Fin t) :=
    fun _ x y => decidable_of_iff (∀ j, x j = y j) funext_iff.symm
  infer_instance

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
