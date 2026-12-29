/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRawSize
public import IntervalSums.UniformDirect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the compressed supplemental alphabet

Two raw sources and one seed family per tag suffice. The separate
source tests require only one seed at their selected distance.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m M N n u L : ℕ} {S A I Z : Type} [Fintype I] {Q : ℝ}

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

private theorem add_two {a b k : ℕ} (h : a ≤ 2^k) (g : b ≤ 2^k) : a+b ≤ 2^(k+1) := by
  rw [pow_succ]
  omega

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

variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)

include hn
private theorem pair_bound (z : Z) (τ : Tag n m) :
    Nat.card (SmallPair M P V μ hμ weighted z τ) ≤ 2^(38*u) := by
  have ht (b : Bool) :=
    Origin.raw_count R (offset P V z b τ) (header M P V μ hμ weighted z b τ) hN
      (ShortHeader.exponent_bound (max_le
        (span_bound (heights P V μ hμ weighted) hn _ _ _)
        (span_bound (heights P V μ hμ weighted) hn _ _ _)))
  unfold SmallPair
  rw [Nat.card_pi,Fintype.prod_bool,show 38*u = 19*u+19*u by omega]
  exact mul_two (ht true) (ht false)


set_option maxHeartbeats 600000 in
private theorem column_bound [Fintype Z] (hz : Fintype.card Z ≤ N) :
    Nat.card (SmallColumn m M P V μ hμ weighted) ≤ 2^(57*u) := by
  have he : Nat.card Z ≤ 2^u := by
    rw [Nat.card_eq_fintype_card]
    have := (enlarged_spec N Q).1.trans R.input
    omega
  rw [show 57*u = u + (u + (17*u + 38*u)) by omega]
  apply le_trans (sum_bound (W := 2^(u+(17*u+38*u))) ?_) (mul_two he le_rfl)
  intro z
  rw [Nat.card_prod]
  apply mul_two R.seed
  exact (sum_bound (pair_bound R hn hN P V μ hμ weighted z)).trans
    (mul_two (tags_bound R hN) le_rfl)

set_option maxHeartbeats 600000 in
private theorem site_bound (X : Heights n I L) (hL : L+2 ≤ (2^u)^5) :
    Nat.card (SmallSites m M X) ≤ 2^(35*u) := by
  rw [show 35*u = 15*u + (u + 19*u) by omega]
  apply le_trans (sum_bound (W := 2^(u+19*u)) ?_) (mul_two (sites_bound R hN hL) le_rfl)
  intro G
  let f : G.Stage M → PhysicalSeeds m M := fun y =>
    Function.update (Classical.choice inferInstance : PhysicalSeeds m M) G.d y
  have hf : Function.Injective f := by
    intro x y he
    simpa only [f, Function.update_self] using congrFun he G.d
  rw [Nat.card_prod]
  exact mul_two ((Nat.card_le_card_of_injective f hf).trans R.seed)
    (Origin.raw_count R G.d (G.Header X M) hN (ShortHeader.exponent_bound (max_le
      (span_bound X hn _ _ _) (span_bound X hn _ _ _))))


set_option maxHeartbeats 600000 in
theorem small_count [Fintype Z] (hi : Fintype.card I ≤ N) (hz : Fintype.card Z ≤ N)
    (he : 0 < ε) (heQ : 1/ε ≤ Q) :
    Nat.card (SmallExtra m M P V μ hμ weighted) ≤ 2^(58*u) := by
  obtain ⟨hl,hu⟩ := enlarged_spec N Q
  have hp := R.pos
  have hg := R.input
  have hL := (Size.depth V (by omega : 32 ≤ enlarged N Q) (by omega) (by omega)
    he (heQ.trans hu)).trans (Nat.pow_le_pow_left hg _)
  have hc : Nat.card ((I × Bool) ⊕ Z) ≤ 2^(35*u) := by
    rw [Nat.card_sum,Nat.card_prod,Nat.card_eq_fintype_card (α := I),
      Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,Nat.card_eq_fintype_card]
    have h₃ : Fintype.card I * 2 + Fintype.card Z ≤ 2^(u+2) := by
      rw [pow_add]
      norm_num
      omega
    exact h₃.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := site_bound R hn hN (heights P V μ hμ weighted) hL
  have hh := column_bound R hn hN P V μ hμ weighted hz
  have hs' := (add_two hs hc).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 35*u+1 ≤ 57*u))
  unfold SmallExtra
  rw [Nat.card_sum,Nat.card_sum]
  exact (add_two hh hs').trans (Nat.pow_le_pow_right (by decide) (by omega))


omit R hn hN in
theorem small_size (a : ℕ) :
    ∃ C : ℕ, ∀ (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card Z ≤ N →
      0 < ε → 1/ε ≤ Q → 1 ≤ Q →
      (Nat.card (SmallExtra (height a Q) (moment .infty n Q) P V μ hμ weighted) : ℝ) ≤
        (2:ℝ)^(C * (Q * logTwo (2*Q))) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := general_resources a
  refine ⟨58*C,?_⟩
  intro n N Q ε S A I Z _ _ P V μ hμ weighted hn hN hi hz he heQ hQ
  obtain ⟨u,hu,R⟩ := hC n N Q hn hN hQ
  have hh := small_count R (by omega) hN P V μ hμ weighted hi hz he heQ
  apply le_trans _ (general_absorb (hn.trans hN) 58 hu)
  exact_mod_cast hh

end
end IntervalSums.TurnRead.Physical.Direct

