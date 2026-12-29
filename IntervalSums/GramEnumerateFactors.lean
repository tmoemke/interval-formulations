/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateBranch
public import IntervalSums.GramEnumerateExtraList
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Multiplicities in the source and address enumerators

All estimates count candidate codes before testing descriptors and
transcript masks. The two orientations of a pair use distinct factors,
and the compressed measurement allows all four sites together.
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  TurnRead.Physical TurnRead.Physical.Direct Enumerate
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M N u H k l : ℕ} {Q : ℝ} {small : Bool}

theorem sum_bound {J : Type} [Fintype J] {f : J → ℕ}
    (hj : Within (2^u) (Nat.card J) k)
    (hf : ∀ j, Within (2^u) (f j) l) : Within (2^u) (∑ j, f j) (k+l) := by
  refine (sum_le_card_nsmul _ _ _ (fun j _ => hf j)).trans ?_
  rw [card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,pow_add]
  exact Nat.mul_le_mul_right _ hj

theorem prod_bound {J : Type} [Fintype J] {f : J → ℕ}
    (hc : Fintype.card J = k) (hf : ∀ j, Within (2^u) (f j) l) :
    Within (2^u) (∏ j, f j) (l*k) := by
  rw [Within,pow_mul,← hc,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => hf j)

def candidates (small : Bool) (n M : ℕ) (d : Fin (IntervalSums.Full.cap m))
    (W : PhysicalHeader) : ℕ :=
  Raw.proposals d M W.f (if small then n+2 else 2^W.d)

namespace Room

variable (R : Room n m M N Q u small)
include R

theorem two : 2 ≤ 2^u :=
  (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) R.pos)

theorem one : Within (2^u) 1 1 := Within.one (le_trans (by decide : 1 ≤ 2) R.two)

theorem cap : Within (2^u) (2^IntervalSums.Full.cap m) 4 := by
  rw [Within,← pow_mul]
  have hm := Nat.lt_two_pow_self.trans_le R.grid
  apply Nat.pow_le_pow_right (by decide)
  unfold IntervalSums.Full.cap
  omega

theorem marks : Within (2^u) (2^m) 1 :=
  Within.one (R.grid.trans Nat.lt_two_pow_self.le)

theorem shape {S A I Z : Type} [Fintype I] {ε : ℝ} {P : Instance n A S I Z}
    (V : Scale.Reduction n (Scale.scales P) ε) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (he : 0 < ε) (hε : 1/ε ≤ Q) :
    V.H + 2 ≤ (2^u)^5 := by
  obtain ⟨hl,hu⟩ := enlarged_spec N Q
  exact (Size.depth V (by omega : 32 ≤ enlarged N Q) (by omega) (by omega)
    he (hε.trans hu)).trans (Nat.pow_le_pow_left R.input _)

theorem inputs (hN : n ≤ N) : n+2 ≤ 2^u := by
  have := (enlarged_spec N Q).1.trans R.input
  omega

theorem items {X : Type} [Fintype X] (h : Fintype.card X ≤ N) :
    Within (2^u) (Nat.card X) 1 := by
  rw [Nat.card_eq_fintype_card]
  exact Within.one (h.trans ((Nat.le_add_right _ _).trans ((enlarged_spec N Q).1.trans R.input)))

theorem three : Within (2^u) 3 2 :=
  le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left R.two _)

theorem nine : Within (2^u) 9 4 :=
  le_trans (by decide : 9 ≤ 2^4) (Nat.pow_le_pow_left R.two _)

theorem tags (hN : n ≤ N) : Within (2^u) (Nat.card (Tag n m)) 17 := by
  have ht : Nat.card (Tag n m) = 9 * (2^IntervalSums.Full.cap m) * (2^m)^3 * (n+1)^6 := by
    simp only [Tag, Span, Nat.card_prod, Nat.card_fun, Nat.card_fin]
    simp only [Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_option]
    ring
  rw [ht]
  exact ((R.nine.mul R.cap).mul (R.marks.pow 3)).mul
    ((Within.one ((Nat.le_succ _).trans (R.inputs hN))).pow 6)

theorem sites (hN : n ≤ N) (hH : H+2 ≤ (2^u)^5) :
    Within (2^u) (Nat.card (Site n H m)) 15 := by
  let f : Site n H m → Fin (H+1) × Option Bool × Fin (IntervalSums.Full.cap m) × Span n × Span n :=
    fun G => (G.h,G.dir,G.d,(G.lo,G.hi),G.left,G.right)
  have hf : Function.Injective f := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ he
    simpa [f,and_assoc] using he
  apply (Nat.card_le_card_of_injective f hf).trans
  simp only [Span, Nat.card_prod, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_option]
  have ha : Within (2^u) (n+1) 1 := Within.one ((Nat.le_succ _).trans (R.inputs hN))
  have hb : Within (2^u) (H+1) 5 := (Nat.le_succ _).trans hH
  have hc : Within (2^u) (IntervalSums.Full.cap m) 4 := Nat.lt_two_pow_self.le.trans R.cap
  exact hb.mul (R.three.mul (hc.mul ((ha.mul ha).mul (ha.mul ha))))

omit R in
theorem patterns : Nat.card (Bool → Option Bool) = 9 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
  rfl

theorem pairTags (hN : n ≤ N) (hH : H+2 ≤ (2^u)^5) :
    Within (2^u) (Nat.card (PairTag n H m)) 94 := by
  have ha := Within.add R.two (R.sites hN hH) R.one
  have hb : Within (2^u) (Nat.card (Option (Site n H m))) 17 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
    exact ha
  have ht : Within (2^u) (Nat.card (Bool → Bool → Option (Site n H m))) 68 := by
    rw [Nat.card_fun,Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
    exact (hb.pow 2).pow 2
  have hh : Within (2^u) (Nat.card ((Bool → Option Bool) → Fin (2^m))) 9 := by
    rw [Nat.card_fun,patterns,Nat.card_fin]
    exact R.marks.pow 9
  rw [PairTag,Nat.card_prod]
  apply Within.mul (R.tags hN) (j := 77)
  rw [Nat.card_prod]
  exact ht.mul hh

theorem record (hN : n ≤ N) (d : Fin (IntervalSums.Full.cap m)) (W : PhysicalHeader)
    (hd : W.d = Anchor.localBits (D M d.val)) (hf : W.f < Packets.digits n) :
    Within (2^u) (candidates small n M d W + 1) 29 := by
  have ht : (if small then n+2 else 2^W.d) ≤ 2^u := by
    split
    · exact R.inputs hN
    next h =>
      rw [hd]
      exact Nat.pow_le_pow_right (by decide) (R.raw (Bool.eq_false_iff.mpr h) _)
  apply Within.add R.two _ R.one (i := 27)
  apply (Raw.proposals_bound d M W.f ht).trans
  rw [← pow_mul]
  have hm := Nat.lt_two_pow_self.trans_le R.grid
  have he := R.envelope
  have hh := hf.trans_le R.digits
  apply Nat.pow_le_pow_right (by decide)
  omega

end Room
end
end IntervalSums.Signed.Gram.Candidates
