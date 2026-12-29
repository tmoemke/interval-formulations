/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateRaw
public import IntervalSums.GramEnumerateTop

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Prefilter bound for the full and cut-indexed raw readers
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band Comparison.Pivot Upper
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {a t d : ℕ}

def panelCount (a f t : ℕ) :=
  (Enumerate.rows ((perfect a).size+1) 2).entries.length *
    (Fintype.card (LeafCode (perfect a).size f) * t)^2

theorem panel_le (a D f t : ℕ) (ht : 0 < t) :
    Nat.card (Answers a D f t) ≤ panelCount a f t := by
  letI := panels a D f t
  letI := names (perfect a).size D f
  let J := Fintype.card (LeafCode (perfect a).size f)
  have hc : Fintype.card (Name a D f) ≤ J :=
    Fintype.card_le_of_surjective _ (makeName_onto (perfect a).size D f)
  have hj : 0 < J := Fintype.card_pos
  rw [Answers,Nat.card_sigma]
  refine (sum_le_card_nsmul _ _ ((J*t)^2) ?_).trans ?_
  · intro K _
    rw [Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card (α := ↥K.val),
      Fintype.card_coe,Nat.card_eq_fintype_card]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos hj ht) K.property)
  rw [card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (key_card _ _)

theorem panel_count (a f : ℕ) {l : ℕ} (ht : t ≤ 2^l) :
    panelCount a f t ≤ 2^(6*a+4*f+2*l+10) := by
  have he : (perfect a).size+1 = 2^a := by
    rw [perfect_size]
    exact Nat.sub_add_cancel (Nat.two_pow_pos a)
  have hk : (Enumerate.rows ((perfect a).size+1) 2).entries.length ≤ (2^a)^2 := by
    rw [Enumeration.length]
    apply (Fintype.card_subtype_le _).trans
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,he]
  have hw : (perfect a).size+2 ≤ 2^(a+1) := by
    rw [pow_succ]
    omega
  have hc : Fintype.card (LeafCode (perfect a).size f) ≤
      2^(f+1)*2^(f+1)*(2^(a+1)*(2^(a+1)*2^1)) :=
    (name_candidates _ f).trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
      (Nat.mul_le_mul hw (Nat.mul_le_mul_right _ hw)))
  apply (Nat.mul_le_mul hk (Nat.pow_le_pow_left (Nat.mul_le_mul hc ht) 2)).trans_eq
  simp only [← pow_add,← pow_mul]
  congr 1
  omega

abbrev Joint (c : Cell) (a D d f U t : ℕ) :=
  Option (Answers a D f t) × Option (Row a D d f c.real (2^a) 0 U)

def jointCount (a D f U t : ℕ) :=
  (panelCount a f t+1)*(topCount a D U+1)

theorem joint_le (c : Cell) (a D d f U t : ℕ) (hD : 0 < D) (ht : 0 < t) :
    Nat.card (Joint c a D d f U t) ≤ jointCount a D f U t := by
  letI := panels a D f t
  letI := fullRows c a D d f U hD
  rw [Joint,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_option]
  exact Nat.mul_le_mul (Nat.add_le_add_right ((Nat.card_eq_fintype_card.symm).trans_le
    (panel_le a D f t ht)) _) (Nat.add_le_add_right ((Nat.card_eq_fintype_card.symm).trans_le
    (top_card c a D d f U hD)) _)

private theorem next {x k : ℕ} (h : x ≤ 2^k) : x+1 ≤ 2^(k+1) := by
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

theorem joint_count (B : Allocation a) (P k f : ℕ) (hs : B.selected = 2^a)
    {l : ℕ} (ht : t ≤ 2^l) :
    jointCount a (D P k) f (U P k) t ≤ 2^(6*a+4*f+2*l+12+3*B.envelope P k) := by
  apply (Nat.mul_le_mul (next (panel_count a f ht)) (next (top_proposals B P k hs))).trans_eq
  rw [← pow_add]
  congr 1
  omega

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
