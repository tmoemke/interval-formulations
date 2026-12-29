/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalAlphabet
public import IntervalSums.UniformResources

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting the padded layer and frame alphabets

One additional bit per occurrence records absence. The remaining
record can be inserted in the unpadded physical product, including
at zero budget where a valid empty row always exists.
-/
namespace IntervalSums.Signed.Gram
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
noncomputable section

variable {n m M N u e : ℕ} {Q : ℝ}

theorem source_count (m : ℕ) : Fintype.card (Source m) ≤ 1000*2^m := by
  have hc : (m+1)^3 ≤ 125*2^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> norm_num
      have hh : (m+1+1)^3 ≤ 2*(m+1)^3 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hm)
        nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]
      exact hh.trans ((Nat.mul_le_mul_left 2 ih).trans (le_of_eq (by ring)))
  change Fintype.card (Σ k : Fin (IntervalSums.Full.cap m), RawRole m k) ≤ _
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ (4*(m+1)^2) ?_).trans ?_
  · intro j _
    simp only [RawRole,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have := j.isLt
    unfold IntervalSums.Full.cap at this
    nlinarith
  rw [card_univ,Fintype.card_fin,smul_eq_mul,IntervalSums.Full.cap]
  nlinarith

namespace LayerPlan
variable (p : LayerPlan n m M)

def headers : PhysicalHeaders m where
  up k i := (p ⟨k,.inl i⟩).header
  verify k i := (p ⟨k,.inr (.inl i)⟩).header
  grid k t l := (p ⟨k,.inr (.inr (t,l))⟩).header

def storeOne (i : Source m) (x : (p i).Entry (budget i)) :
    Row (family m) p.headers M i := by
  let r := x.getD (emptyRow (budget i) (p i).header M i.1.val)
  rcases i with ⟨k,v|v|⟨t,l⟩⟩ <;> exact r

theorem storeOne_inj (i : Source m) (x y : (p i).Entry (budget i))
    (h : x.isSome = y.isSome) (e : p.storeOne i x = p.storeOne i y) : x = y := by
  cases x <;> cases y <;> try contradiction
  · rfl
  rcases i with ⟨k,v|v|⟨t,l⟩⟩ <;> exact congrArg some e

def store (x : p.Column) :
    (Source m → Bool) × (family m).PhysicalRows M p.headers :=
  (fun i => (x i).isSome,rowsOf _ _ fun i => p.storeOne i (x i))

theorem store_inj : Function.Injective p.store := by
  intro x y he
  obtain ⟨h,e⟩ := Prod.ext_iff.mp he
  change rowsOf (family m) p.headers (P := M) (fun i => p.storeOne i (x i)) =
    rowsOf (family m) p.headers (P := M) (fun i => p.storeOne i (y i)) at e
  funext i
  exact p.storeOne_inj i _ _ (congrFun h i) (congrFun (rowsOf_inj (P := M) (family m) p.headers e) i)

theorem layer_bound (R : Resources n m M N Q u) :
    Nat.card p.Column ≤ 2^(1000*2^m + u) := by
  letI : Finite ((family m).PhysicalRows M p.headers) := (family m).physical_finite _ _
  apply (Nat.card_le_card_of_injective p.store p.store_inj).trans
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card (α := Source m),pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (source_count m)) (R.rows _ _)

end LayerPlan

namespace FramePlan

theorem frame_bound (p : FramePlan n m M e) (R : Resources n m M N Q u) :
    Nat.card p.Column ≤ 2^(e*(1000*2^m + 2*u)) := by
  letI : ∀ b, ∀ s, Fintype (p s b).Column := fun b s => (p s b).alphabet
  rw [Column,Nat.card_pi,Nat.mul_comm e,pow_mul]
  conv_rhs => rw [← Fintype.card_fin e,← card_univ,← prod_const]
  apply prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun b _ => ?_)
  rw [Nat.card_sigma]
  refine (sum_le_card_nsmul _ _ _ (fun s _ => (p s b).layer_bound R)).trans ?_
  rw [card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
  exact (Nat.mul_le_mul_right _ R.seed).trans_eq (by rw [← pow_add]; congr 1; omega)

end FramePlan
end
end IntervalSums.Signed.Gram
