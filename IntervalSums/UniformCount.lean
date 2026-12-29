/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRecords
public import IntervalSums.UniformPairSize
public import IntervalSums.UniformDirectSize
public import IntervalSums.UniformFamilyBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Number of rows of the fixed uniform table

One tag suffices to encode a cover site. The three other parts of
the table are controlled by their respective storage bounds.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Finset Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Lower Mixed Direct
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m M N n u L : ℕ} {I : Type} [Fintype I] {Q : ℝ}

private theorem cover_count (R : Resources n m M N Q u) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hL : L+2 ≤ (2^u)^5) :
    Nat.card (Site n L m ⊕ I × Bool) ≤ 2^(91*u) := by
  let f : Site n L m → PairTag n L m := fun G => (default,fun _ _ => some G,default)
  have hf : Function.Injective f :=
    fun _ _ h => Option.some.inj (congrArg (fun τ : PairTag n L m => τ.2.1 true true) h)
  have hs := (Nat.card_le_card_of_injective f hf).trans (PairSize.tags R hN hL)
  have hp := R.pos
  have ht := (enlarged_spec N Q).1.trans R.input
  have hb : Nat.card (I × Bool) ≤ 2^(90*u) := by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := I),
      Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u+1 ≤ 90*u))
    rw [pow_succ]
    omega
  rw [Nat.card_sum]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 90*u+1 ≤ 91*u))
  rw [pow_succ]
  omega

private theorem add_count {A B : Type} [Finite A] [Finite B] {a b : ℕ}
    (hN : 2 ≤ N) (hQ : 1 ≤ Q)
    (hx : (Nat.card A : ℝ) ≤ (2:ℝ)^(a*(Q * logTwo (2*Q))) * (N:ℝ)^a)
    (hy : (Nat.card B : ℝ) ≤ (2:ℝ)^(b*(Q * logTwo (2*Q))) * (N:ℝ)^b) :
    (Nat.card (A ⊕ B) : ℝ) ≤
      (2:ℝ)^((↑(a+b+1:ℕ):ℝ)*(Q * logTwo (2*Q))) * (N:ℝ)^(a+b+1) := by
  let T := Q * logTwo (2*Q)
  let W := (2:ℝ)^T * (N:ℝ)
  have he (k : ℕ) : (2:ℝ)^((k:ℝ)*T) * (N:ℝ)^k = W^k := by
    rw [mul_comm (k:ℝ) T,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_pow ..).symm
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have ht : 0 ≤ T := mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hw : 2 ≤ W := hn.trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) ht))
  have hu : 1 ≤ W := by linarith
  rw [Nat.card_sum,Nat.cast_add]
  rw [he] at hx hy ⊢
  apply (add_le_add (hx.trans (pow_le_pow_right₀ hu (by omega : a ≤ a+b)))
    (hy.trans (pow_le_pow_right₀ hu (by omega : b ≤ a+b)))).trans
  rw [← mul_two,pow_succ]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem uniform_count (a : ℕ) :
    ∃ C : ℕ, ∀ (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hn : 0 < n),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      (Nat.card (UniformColumns P V hε hε' μ hμ hn (height a Q) (moment .infty n Q)) : ℝ) ≤
        (2:ℝ)^(C * (Q * logTwo (2*Q))) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := Upper.Uniform.table_size a 16
  obtain ⟨D,hD⟩ := Direct.small_size a
  obtain ⟨E,hE⟩ := Direct.pair_size a
  obtain ⟨F,hF⟩ := general_resources a
  refine ⟨C + (D + (91*F + E + 1) + 1) + 1,?_⟩
  intro n N Q ε S A I Z _ _ _ _ P V hε hε' μ hμ hn hn₂ hN hi hs ha hz heQ hQ
  let m := height a Q
  let M := moment .infty n Q
  have hc := hC n N Q ε S A I Z P V (fixedFamily P V hε hε' μ hμ hn m M)
    hn₂ hN hi hs ha hz hε hε' heQ hQ
  have hd := hD n N Q ε S A I Z P V μ hμ false hn₂ hN hi hz hε heQ hQ
  have he := hE n N Q ε S A I Z P V μ hμ hn₂ hN hi hz hε heQ hQ
  obtain ⟨u,hu,R⟩ := hF n N Q hn₂ hN hQ
  obtain ⟨hl,hu'⟩ := enlarged_spec N Q
  have hL := (Size.depth V (by omega : 32 ≤ enlarged N Q) (by omega) (by omega)
    hε (heQ.trans hu')).trans (Nat.pow_le_pow_left R.input _)
  have h₂ := hn₂.trans hN
  have hf : (Nat.card (Site n V.H m ⊕ I × Bool) : ℝ) ≤
      (2:ℝ)^((↑(91*F : ℕ):ℝ)*(Q*logTwo (2*Q))) * (N:ℝ)^(91*F) := by
    apply le_trans _ (general_absorb h₂ 91 hu)
    exact_mod_cast cover_count R hN hi hL
  exact add_count h₂ hQ hc (add_count h₂ hQ hd (add_count h₂ hQ hf he))

end
end IntervalSums.TurnRead.Physical
