/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CatalogueSampling
public import IntervalSums.SignedRounding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A projected LP on the catalogue and directional shift slacks

This is a construction for an arbitrary fixed layout and score vector
on accepted words. Its number of nonnegativity inequalities is the number
of catalogue entries plus two slacks per address and distance. The word
coefficients do not appear in the constraint matrix. Both the choice of
layout and the approximation hypotheses are separate from this size count.
-/
namespace IntervalSums.Upper.NamedKey
open Finset Classical Flow Signed Mixed Lower
noncomputable section

set_option synthInstance.maxSize 2048

namespace Layout
variable {n m P r : ℕ} {Ω J : Type}

private theorem product_bound {e : ℕ} (f : Fin e → ℝ) (hf : ∀ b, 0 ≤ f b)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ b, (f b)^e ≤ R) : ∏ b, f b ≤ R := by
  cases e with
  | zero => simpa using hR
  | succ e =>
    obtain ⟨b,_,hb⟩ := exists_max_image univ f univ_nonempty
    refine le_trans (prod_le_prod₀ (fun j _ => hf j) hb) ?_
    simpa using h b

def Bound (a e : ℕ) (r : ℕ → ℕ) : Prop :=
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      ∀ (Ω J : Type) [Fintype J] (B : Layout n (height a Q) (moment p n Q) (r (height a Q)) e Ω J),
      (Nat.card B.Column : ℝ) ≤ Fintype.card J *
        ((2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C)

theorem size_of_bound {a e : ℕ} {r : ℕ → ℕ} (hb : CatalogueBound a e r) :
    Bound a e r := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,?_⟩
  intro p n N Q hn hN hQ h Ω J _ B
  rw [Column,Nat.card_sigma,Nat.cast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun j _ => ?_)).trans
  · rw [card_univ,nsmul_eq_mul]
  rw [Nat.card_pi,Nat.cast_prod]
  apply product_bound _ (fun b => Nat.cast_nonneg _) _ (fun b =>
    hC p n N Q hn hN hQ h (B.alloc j b) (B.headers j b))
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh : 0 ≤ logTwo (2 + beta p n Q) := zero_le_one.trans
    (rate_one p n (zero_lt_one.trans_le hQ))
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) hh))) (one_le_pow₀ hN')

theorem size (a r e : ℕ) : Bound a e (fun _ => r) :=
  size_of_bound (catalogue_size a r e)

end Layout

namespace Program

variable {n m P r e H : ℕ} {S A I D J : Type} [Fintype A]
    (X : Instance n A S I D)
    (B : Layout n m P r e (AcceptedWord X × Fin (2^H)) J)
    (a : AcceptedWord X → D → ℕ) (h : D → ℕ)
    (Y : AcceptedWord X → D → ℝ)

abbrev Column := B.Column ⊕ D × Bool × Fin (Full.cap m)

def records (ω : AcceptedWord X) : Column X B → ℝ :=
  Sum.elim (averaged (ShiftRows.weights H) B.records ω)
    (fun z => ShiftRows.slack (fun x => a x z.1) H (h z.1) (Full.cap m) ω z.2)

omit [Fintype A] in
theorem nonneg (ω : AcceptedWord X) (c : Column X B) : 0 ≤ records X B a h ω c := by
  cases c with
  | inl c => exact averaged_nonneg _ _ (ShiftRows.nonneg H) B.records_nonneg ω c
  | inr d => exact ShiftRows.slack_nonneg (fun x => a x d.1) (h d.1) ω d.2

variable {p : AcceptedWord X → ℝ}

theorem local_positive (hp : Positive p (records X B a h)) :
    Positive p (averaged (ShiftRows.weights H) B.records) :=
  fun c => hp (.inl c)

theorem shift_bound (ht : ∑ ω, p ω = 1) (hp : Positive p (records X B a h)) (d : D) :
    eval p (average (ShiftRows.weights H) (fun z =>
      Shift.penalty H (h d) (Full.cap m) (ShiftRows.center (fun ω => a ω d) z) (2^m))) ≤
        324 / 2^m :=
  ShiftRows.penalty p (fun ω => a ω d) (h d) ht (fun i => hp (.inr (d,i))) (by positivity)

variable [Fintype J] [Fintype D]

instance columnFinite : Fintype (Column X B) := Fintype.ofFinite _

omit [Fintype A] in
theorem inequalities :
    Fintype.card (Column X B) = Nat.card B.Column + Fintype.card D * (2 * Full.cap m) := by
  rw [← Nat.card_eq_fintype_card,Column,Nat.card_sum,Nat.card_eq_fintype_card
    (α := D × Bool × Fin (Full.cap m))]
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

theorem linear :
    ∃ row : Fields (Column X B) (axes n A D) → Fields (Column X B) (axes n A D) → ℝ,
      ∀ e v, (e,v) ∈ region X (records X B a h) Y ↔
        ∃ w : Column X B → ℝ, (∀ c, 0 ≤ w c) ∧
          ∀ i, ∑ j, pack 1 w (Sum.elim e v) j * row i j = 0 :=
  lp X (records X B a h) Y

end Program
end
end IntervalSums.Upper.NamedKey
