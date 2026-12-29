/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapCorrect
public import IntervalSums.AdaptiveCode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Counting stores and rule copies

A leading one distinguishes tapes of different lengths. Two tapes and
the binary pivot counter suffice, also during a scan with many choices.
-/
namespace IntervalSums.Adaptive.Cap
open Machine CutCommonWord
variable {n : ℕ} (P : Config n)

private def rankTape : Tape → ℕ
  | [] => 1
  | b :: t => 2 * rankTape t + b.toNat

private theorem rank_bounds (t : Tape) :
    0 < rankTape t ∧ rankTape t < 2 ^ (t.length + 1) := by
  induction t with
  | nil => exact ⟨by decide,by decide⟩
  | cons b t ih =>
    rw [rankTape,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem rank_inj : Function.Injective rankTape := by
  intro t u e
  induction t generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons b u =>
      have := (rank_bounds u).1
      simp only [rankTape] at e
      omega
  | cons a t ih =>
    have := (rank_bounds t).1
    cases u with
    | nil =>
      simp only [rankTape] at e
      omega
    | cons b u =>
      simp only [rankTape] at e
      cases a <;> cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] at e
      all_goals first | omega | exact congrArg (List.cons _) (ih (by omega))

def address (w : Store P) :
    Fin (2 ^ (budget P.C P.T + 1)) × Fin (2 ^ (budget P.C P.T + 1)) × Fin (2 ^ digits P.T) :=
  let key (d : Bool) : Fin (2 ^ (budget P.C P.T + 1)) :=
    ⟨rankTape (w.val.side d).code,(rank_bounds _).2.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (View.code_bound (w.property.2 d).1 P.hc (w.property.2 d).2)))⟩
  (key false,key true,⟨w.val.b,w.property.1.trans_lt Nat.lt_log2_self⟩)

theorem address_inj : Function.Injective (address P) := by
  rintro ⟨⟨l,r,b⟩,h⟩ ⟨⟨l',r',b'⟩,h'⟩ e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  obtain ⟨s,t⟩ := Prod.mk.inj v
  have eq1 : l = l' := View.code_inj (rank_inj (congrArg Fin.val u))
  have eq2 : r = r' := View.code_inj (rank_inj (congrArg Fin.val s))
  have eq3 : b = b' := congrArg Fin.val t
  subst l' r' b'
  rfl

noncomputable instance stores : Fintype (Store P) :=
  Fintype.ofInjective _ (address_inj P)

def bits := (budget P.C P.T + 1) + (budget P.C P.T + 1) + digits P.T

theorem store_count : Fintype.card (Store P) ≤ 2 ^ bits P := by
  apply (Fintype.card_le_of_injective _ (address_inj P)).trans
  simp only [Fintype.card_prod,Fintype.card_fin,bits,pow_add,mul_assoc,le_refl]

/-- An explicit constant in the exponent, with integer division. -/
theorem bits_le : bits P ≤ 200 * digits P.C * (1 + P.T/P.C) := by
  have h : 1 ≤ digits P.C := Nat.succ_pos _
  have g : P.T/P.C ≤ digits P.C * (P.T/P.C) := Nat.le_mul_of_pos_left _ h
  have := digits_budget P.T P.C P.hc
  simp only [bits,budget,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm (digits P.C) 4 (P.T/P.C)]
  omega

namespace Layout
variable {S R A : Type} {G : Grammar S R A} (L : Layout G n) (P : Config n)

noncomputable instance (priority := 1100) rules [Fintype R] : Fintype (L.Rule P) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

theorem state_count [Fintype S] :
    Fintype.card (S × Store P) ≤ Fintype.card S * 2 ^ bits P := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_left _ (store_count P)

theorem rule_count [Fintype R] :
    Fintype.card (L.Rule P) ≤ Fintype.card R * 2 ^ bits P :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (state_count P)

end Layout
end IntervalSums.Adaptive.Cap
