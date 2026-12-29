/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPairRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the tagged pair table

The four candidate sites and nine bucket labels are auxiliary data
of one tag per address. The physical measurements use at most four
raw sources. Their policy is absent from the count.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m M N n u L : ℕ} {S A I Z : Type} [Fintype I] {Q : ℝ}

namespace PairSize
private theorem span_bound (X : Heights n I L) (hn : 0 < n) (h : ℕ)
    (u v : Fin (n+1)) :
    X.T h (v.val+1) - X.T h u.val ≤ 5 * n := by
  have hm := (X.separated h).strict.monotone
  have h₀ := hm (Nat.zero_le u.val)
  rw [X.start] at h₀
  exact (sub_le_self _ h₀).trans ((hm v.isLt).trans (X.stop h hn))

private theorem sum_bound {J : Type} [Fintype J] {B : J → Type} [∀ j, Finite (B j)]
    {W : ℕ} (h : ∀ j, Nat.card (B j) ≤ W) :
    Nat.card (Σ j, B j) ≤ Nat.card J * W := by
  rw [Nat.card_sigma]
  simpa only [smul_eq_mul,card_univ,Nat.card_eq_fintype_card] using
    sum_le_card_nsmul univ (fun j => Nat.card (B j)) W (fun j _ => h j)

private theorem tag_count (n m : ℕ) :
    Nat.card (Tag n m) = 9 * (2^Full.cap m) * (2^m)^3 * (n+1)^6 := by
  simp only [Tag, Span, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card,
    Fintype.card_bool,Fintype.card_option]
  ring

private theorem site_count (n L m : ℕ) :
    Nat.card (Site n L m) ≤ (L+1) * 3 * Full.cap m * (n+1)^4 := by
  let f : Site n L m → Fin (L+1) × Option Bool × Fin (Full.cap m) × Span n × Span n :=
    fun G => (G.h,G.dir,G.d,(G.lo,G.hi),G.left,G.right)
  have hf : Function.Injective f := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ he
    simpa [f,and_assoc] using he
  apply (Nat.card_le_card_of_injective f hf).trans_eq
  simp only [Span, Nat.card_prod, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card,
    Fintype.card_bool,Fintype.card_option]
  ring



private theorem mul_two {a b k i : ℕ} (h : a ≤ 2^k) (g : b ≤ 2^i) :
    a*b ≤ 2^(k+i) := by
  rw [pow_add]
  exact Nat.mul_le_mul h g

variable (R : Resources n m M N Q u) (hn : 0 < n) (hN : n ≤ N)
include R hN

private theorem tags_bound : Nat.card (Tag n m) ≤ 2^(17*u) := by
  have hp := R.pos
  have hm := R.grid
  have hb : n+1 ≤ 2^u := by have := (enlarged_spec N Q).1.trans R.input; omega
  have hc : 2^Full.cap m ≤ 2^(4*u) :=
    Nat.pow_le_pow_right (by decide) (by unfold Full.cap; omega)
  have he : 9 ≤ 2^(4*u) :=
    (show 9 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hg : (2^m)^3 ≤ 2^(3*u) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht := Nat.pow_le_pow_left hb 6
  rw [← pow_mul] at ht
  rw [tag_count,show 17*u = 4*u+4*u+3*u+u*6 by omega]
  exact mul_two (mul_two (mul_two he hc) hg) ht


private theorem sites_bound (hL : L+2 ≤ (2^u)^5) :
    Nat.card (Site n L m) ≤ 2^(15*u) := by
  have hp := R.pos
  have hm := R.grid
  have hb : n+1 ≤ 2^u := by have := (enlarged_spec N Q).1.trans R.input; omega
  have hc : Full.cap m ≤ 2^(4*u) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (by unfold Full.cap; omega))
  have he : 3 ≤ 2^(2*u) :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hg : L+1 ≤ 2^(u*5) := by rw [pow_mul]; omega
  have ht := Nat.pow_le_pow_left hb 4
  rw [← pow_mul] at ht
  apply (site_count n L m).trans
  rw [show 15*u = u*5+2*u+4*u+u*4 by omega]
  exact mul_two (mul_two (mul_two hg he) hc) ht

omit R hN in
private theorem patterns : Nat.card (Bool → Option Bool) = 9 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
  rfl

theorem tags (hL : L+2 ≤ (2^u)^5) :
    Nat.card (PairTag n L m) ≤ 2^(90*u) := by
  have hp := R.pos
  have hm := R.grid
  have ho : Nat.card (Option (Site n L m)) ≤ 2^(16*u) := by
    have hh := sites_bound R hN hL
    rw [Nat.card_eq_fintype_card] at hh
    rw [Nat.card_eq_fintype_card,Fintype.card_option]
    apply Nat.succ_le_of_lt (hh.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have ht : Nat.card (Bool → Bool → Option (Site n L m)) ≤ 2^(64*u) := by
    rw [Nat.card_fun,Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
      show 64*u = 16*u*2*2 by omega,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left ho 2) 2
  have hb : Nat.card ((Bool → Option Bool) → Fin (2^m)) ≤ 2^(9*u) := by
    rw [Nat.card_fun,patterns,Nat.card_fin,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [PairTag,Nat.card_prod,show 90*u = 17*u+(64*u+9*u) by omega]
  apply mul_two (tags_bound R hN)
  rw [Nat.card_prod]
  exact mul_two ht hb

include hn

private theorem raw_slice (Y : Heights n I L) (G : Bool × Bool → Site n L m) :
    Nat.card (Slice M Y G) ≤ 2^(76*u) := by
  have ht (b : Bool × Bool) :=
    Origin.raw_count R (G b).d ((G b).Header Y M) hN
      (ShortHeader.exponent_bound (max_le
        (span_bound Y hn _ _ _)
        (span_bound Y hn _ _ _)))
  rw [Slice,Nat.card_pi]
  apply (prod_le_prod' (fun b _ => ht b)).trans
  rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_bool,← pow_mul,
    show 19*u*(2*2) = 76*u by omega]

variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)

private theorem pair_slice (z : Z) (τ : PairTag n V.H m) :
    Nat.card (PairSlice M P V μ hμ z τ) ≤ 2^(80*u) := by
  have hp := R.pos
  have he : Nat.card (Bool → Option Bool) ≤ 2^(4*u) :=
    patterns.le.trans ((show 9 ≤ 2^4 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show 80*u = 4*u+76*u by omega]
  exact (sum_bound (fun pat => raw_slice R hn hN (heights P V μ hμ false)
    (pairSites P V z τ pat))).trans (mul_two he le_rfl)

theorem count [Fintype Z] (hi : Fintype.card I ≤ N) (hz : Fintype.card Z ≤ N)
    (he : 0 < ε) (heQ : 1/ε ≤ Q) :
    Nat.card (PairColumn m M P V μ hμ) ≤ 2^(172*u) := by
  obtain ⟨hl,hu⟩ := enlarged_spec N Q
  have hL := (Size.depth V (by omega : 32 ≤ enlarged N Q) (by omega) (by omega)
    he (heQ.trans hu)).trans (Nat.pow_le_pow_left R.input _)
  have he' : Nat.card Z ≤ 2^u := by
    rw [Nat.card_eq_fintype_card]
    have := R.input
    omega
  rw [show 172*u = u+(u+(90*u+80*u)) by omega]
  apply le_trans (sum_bound (W := 2^(u+(90*u+80*u))) ?_) (mul_two he' le_rfl)
  intro z
  rw [Nat.card_prod]
  apply mul_two R.seed
  exact (sum_bound (pair_slice R hn hN P V μ hμ z)).trans (mul_two (tags R hN hL) le_rfl)

end PairSize

theorem pair_size (a : ℕ) :
    ∃ C : ℕ, ∀ (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card Z ≤ N →
      0 < ε → 1/ε ≤ Q → 1 ≤ Q →
      (Nat.card (PairColumn (height a Q) (moment .infty n Q) P V μ hμ) : ℝ) ≤
        (2:ℝ)^(C * (Q * logTwo (2*Q))) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := general_resources a
  refine ⟨172*C,?_⟩
  intro n N Q ε S A I Z _ _ P V μ hμ hn hN hi hz he heQ hQ
  obtain ⟨u,hu,R⟩ := hC n N Q hn hN hQ
  have hh := PairSize.count R (by omega) hN P V μ hμ hi hz he heQ
  apply le_trans _ (general_absorb (hn.trans hN) 172 hu)
  exact_mod_cast hh

end
end IntervalSums.TurnRead.Physical.Direct
