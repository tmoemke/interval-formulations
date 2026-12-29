/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramAllowance
public import IntervalSums.GramProgramTime
public import IntervalSums.SourceSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common budget for the decorated grammar

The height includes a term proportional to the number of scales
times a logarithm of the word length. The product in the first
size hypothesis pays for this term. The second version instead
uses the square of a budget for a linear input parameter.
-/

namespace IntervalSums.Signed.Gram.Grammar

open Classical Enumerate Upper Upper.NamedKey.GridFit

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

variable {B N n m : ℕ} {S A I Z : Type} [Fintype I] {ε : ℝ}

theorem height_le_exponent (he : 0 < ε) (he' : ε ≤ 1) :
    height 17 (1/ε) ≤ Optimization.exponent ε := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  refine (height_bounds 17 ((one_le_div he).mpr he')).2.1.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ he]
  exact le_trans (by norm_num : (2:ℝ)^(17+1) * 1 ≤ 2^19)
    (Optimization.resolution_bound he)

private theorem depth_le (he : 0 < ε) (hN : n + m * (n+1) ≤ N) :
    Scale.height n m (8*n / ε) ≤ Enumerate.budget N ε := by
  let e := Optimization.exponent ε
  have hc : ⌈8 * (n:ℝ) / ε⌉₊ ≤ n * 2^e := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [div_le_iff₀ he,mul_assoc]
    have h : (8:ℝ) ≤ 2^e * ε :=
      le_trans (by norm_num : (8:ℝ) ≤ 2^19) (Optimization.resolution_bound he)
    rw [mul_comm 8]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  have hc' : Nat.clog 2 ⌈8 * (n:ℝ) / ε⌉₊ ≤ (n+1) * 2^e :=
    Nat.clog_le_of_le_pow ((hc.trans (Nat.mul_le_mul_right _ (Nat.le_succ n))).trans
      Nat.lt_two_pow_self.le)
  have ht : Nat.clog 2 n ≤ n * 2^e := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  refine (Nat.add_le_add ht (Nat.mul_le_mul_left m hc')).trans ?_
  rw [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul hN
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 165388))))

theorem allowance {H i : ℕ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 1 ≤ N)
    (hn : n + i * (n+1) ≤ N) (hH : H ≤ Scale.height n i (8*n/ε))
    (hB : Enumerate.budget N ε ≤ B) :
    Allowance B n H (height 17 (1/ε)) ∧ 1024 ≤ B ∧ n+2 ≤ B ∧ N ≤ B ∧
    2^Optimization.exponent ε ≤ B := by
  let e := Optimization.exponent ε
  let m := height 17 (1/ε)
  have hm : 2^m ≤ 2^e := Nat.pow_le_pow_right (by decide) (height_le_exponent he he')
  have hk : 2^(165388 * 2^e) ≤ B := (Nat.le_mul_of_pos_left _ hp).trans hB
  have hc : 1024 ≤ 2^(165388 * 2^e) := by
    have := Nat.two_pow_pos e
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ 165388 * 2^e)
  have hu : 2^e ≤ B := (Nat.le_mul_of_pos_left _ (by decide : 0 < 165388)).trans
    (Nat.lt_two_pow_self.le.trans hk)
  have hx : N * 1024 ≤ B := (Nat.mul_le_mul_left _ hc).trans hB
  have ha := depth_le he hn
  refine ⟨⟨by omega,by omega,hH.trans (ha.trans hB),hm.trans hu,?_,?_⟩,
    hc.trans hk,by omega,by omega,hu⟩
  · exact (Nat.pow_le_pow_right (by decide) (hm.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 165388)))).trans hk
  · have hs : m+1 ≤ 2^e := Nat.lt_two_pow_self.trans_le hm
    exact (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul (by decide : 2 ≤ 165388) hs)).trans hk

variable [Fintype S] [Fintype A] [Fintype Z]
    {P : Instance n A S I Z} (V : Scale.Reduction n (Scale.scales P) ε)

structure Resources (B : ℕ) (P : Instance n A S I Z)
    (V : Scale.Reduction n (Scale.scales P) ε) (m : ℕ) : Prop
    extends Allowance B n V.H m where
  large : 1024 ≤ B
  inputs : Fintype.card I ≤ B
  alphabet : Fintype.card A ≤ B
  addresses : Fintype.card Z ≤ B
  nodes : Within B (Fintype.card (Nodes n V.H (Scale.digits ε) (Size.memory m) S)) 104
  choice : Within B (Fintype.card (TurnRead.Choice P V (Size.memory m))) 104

theorem resources (he : 0 < ε) (he' : ε ≤ 1) (hp : 1 ≤ N)
    (hn : n + Fintype.card I * (n+1) ≤ N)
    (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N) (hz : Fintype.card Z ≤ N)
    (hB : Enumerate.budget N ε ≤ B) : Resources B P V (height 17 (1/ε)) := by
  let m := height 17 (1/ε)
  obtain ⟨a,h₀,hn',hN,heB⟩ := allowance he he' hp hn (Scale.short P V) hB
  have hi : Fintype.card I ≤ B := by
    have := Nat.le_mul_of_pos_right (Fintype.card I) (show 0 < n+1 by omega)
    omega
  have h₂ := a.two
  have hD : 2^Scale.digits ε ≤ B := by
    have hr : (2:ℝ)^Scale.digits ε ≤ 2^Optimization.exponent ε := by
      refine (Scale.digits_bound he he').le.trans ?_
      rw [div_le_iff₀ he]
      exact le_trans (by norm_num : (32:ℝ) ≤ 2^19) (Optimization.resolution_bound he)
    exact (by exact_mod_cast hr : 2^Scale.digits ε ≤ 2^Optimization.exponent ε).trans heB
  refine ⟨a,h₀,hi,ha.trans hN,hz.trans hN,?_,?_⟩
  · have hh := Within.add h₂ (Within.one a.height) (Within.one h₂)
    have hl := Within.one (show n+1 ≤ B by omega)
    have hu := Within.one (hs.trans hN)
    have hd := Within.one hD
    have hs' : Within B (Ordinary.stateBound n V.H (Scale.digits ε) (Fintype.card S)) 15 :=
      ((hh.mul (hl.pow 2)).mul (hu.pow 2)).mul ((hh.mul hd).pow 2)
    have hm : Within B (2^Size.memory m + 1) 4 := by
      rw [Size.memory,pow_add]
      exact Within.add h₂ ((Within.one a.marks).mul (Within.one a.turns))
        (Within.one (by omega))
    have hc := Decorated.state_bound (n := n) (H := V.H) (S := S)
      (B := Fin (2^Size.memory m)) (Scale.digits_pos he he')
    rw [Fintype.card_fin] at hc
    exact hc.trans (Within.raise h₂ (hs'.mul hm) (by decide))
  · have hx : 1/ε ≤ B := by
      have hh : (1:ℝ)/ε ≤ 2^Optimization.exponent ε := by
        rw [div_le_iff₀ he]
        exact le_trans (by norm_num : (1:ℝ) ≤ 2^19) (Optimization.resolution_bound he)
      exact hh.trans (by exact_mod_cast heB)
    have hq : 2^m ≤ B^(0+2) := Within.raise h₂ (Within.one a.marks) (by decide)
    exact (Size.ordinary V (a:=0) (by omega) hn' hi (hs.trans hN) (ha.trans hN)
      he he' hx hq).trans (Nat.pow_le_pow_right (by omega) (by decide : Size.degree 0 ≤ 104))

theorem resources_sq (he : 0 < ε) (he' : ε ≤ 1)
    (hn : n + Fintype.card I + 1 ≤ N)
    (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N) (hz : Fintype.card Z ≤ N)
    (hB : (Enumerate.budget N ε)^2 ≤ B) : Resources B P V (height 17 (1/ε)) := by
  have hN : N ≤ N^2 := Nat.le_self_pow (by decide) _
  apply resources V he he' (N := N^2) (by omega) _ (hs.trans hN) (ha.trans hN) (hz.trans hN)
  · unfold Enumerate.budget at hB ⊢
    rw [mul_pow] at hB
    exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans hB
  rw [pow_two]
  exact le_trans (b := (Fintype.card I + 1) * (n+1))
    (by rw [add_mul,one_mul]; omega) (Nat.mul_le_mul (by omega) (by omega))

end IntervalSums.Signed.Gram.Grammar
