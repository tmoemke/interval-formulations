/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramAllowance
public import IntervalSums.GramFeeWeights
public import IntervalSums.GramOutputWeights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One bound on the weights of the entire Gram calculation
-/
namespace IntervalSums.Signed.Gram
open Flow.TreeGram Enumerate TurnRead.Physical.Direct

theorem Signs.weights {T : Type} {t : Test T} {d b : ℕ} (ht : Signs t)
    (hd : 0 < d) (hb : d ≤ b) : Weights t.read d b := by
  have ha {v : ℚ} (hv : Bound 1 1 1 v) : Bound d 1 b v := by
    simpa using (Bound.unit hd hb).sign_mul hv
  exact ⟨fun _ _ => ha (ht.leaf ..),fun _ _ _ => ha (ht.unary ..),
    fun _ _ _ _ => ha (ht.split ..),fun _ => ha (ht.final _)⟩

/-- Inputs shared by the tests and the Gram recurrence. -/
structure Limits (m c d b : ℕ) : Prop where
  pos : 0 < d
  le : d ≤ b
  shifts : 2^Full.cap m ∣ d
  grid : 2^m ∣ d
  fees : Incidence.feeBound m d ≤ b
  scores : 2^c * d ≤ b

/-- The extra 104 powers allow for the grammar alphabet. -/
def exponent (B n z m u c : ℕ) :=
  B^(u+104) + (16 + 8 * Full.cap m) + c +
    (m + Full.cap m + c * (z * Fintype.card (Tag n m)))

variable {B n H m u b c : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {w : Z → ℝ} {L : Levels I H}
    (F : PriceData P L w)

namespace Allowance

variable (a : Allowance B n H m)
include a

theorem exponent_le {z v : ℕ} (hz : z ≤ B) (hc : Within B c v) :
    Within B (exponent B n z m u c) (u+2*v+139) := by
  have hm := Within.one (Nat.lt_two_pow_self.le.trans a.marks)
  have hk := Within.one a.cap
  have h₁ := Within.add a.two (Within.one (le_trans (by decide : 16 ≤ 60) a.room))
    ((Within.one (le_trans (by decide : 8 ≤ 60) a.room)).mul hk)
  have h₂ := Within.add a.two (Within.add a.two hm hk) (hc.mul ((Within.one hz).mul a.tag))
  have h₃ := Within.add a.two (Within.one (le_refl B) |>.pow (u+104)) h₁
  exact Within.raise a.two (Within.add a.two (Within.add a.two h₃ hc) h₂) (by omega)

omit a in
theorem power_le (z c : ℕ) : B^(u+104) ≤ 2^exponent B n z m u c := by
  apply le_trans Nat.lt_two_pow_self.le
  exact Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)

end Allowance

theorem limits (B u : ℕ) (ho : F.Oracle m b c) (hs : ∀ z, Enumerate.Bits b (F.scale z)) :
    Limits m c (divisor (Literal.prices F m) (m + Full.cap m))
      (2^exponent B n (Fintype.card Z) m u c) := by
  let d := divisor (Literal.prices F m) (m + Full.cap m)
  let t := m + Full.cap m + c * (Fintype.card Z * Fintype.card (Tag n m))
  let r := exponent B n (Fintype.card Z) m u c
  have hd : 0 < d := divisor_pos _ _
  have hx : 2^(m + Full.cap m) ∣ d := divisor_dvd _ _
  have ht : d ≤ 2^t := by
    have hh := divisor_le (Literal.prices F m) (m+Full.cap m)
      (fun i => Literal.price_bits F i.1 i.2 ho hs)
    rwa [Fintype.card_prod] at hh
  have hh {j : ℕ} (hj : j+t ≤ r) : 2^j * d ≤ 2^r := by
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hj
  refine ⟨hd,ht.trans (Nat.pow_le_pow_right (by decide) ?_),
    dvd_trans (pow_dvd_pow _ (Nat.le_add_left _ _)) hx,
    dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) hx,?_,hh ?_⟩
  · unfold exponent t
    omega
  · exact (Nat.mul_le_mul_right d (Nat.lt_two_pow_self (n := 16+8*Full.cap m)).le).trans
      (hh (by unfold r exponent t; omega))
  · unfold r exponent t
    omega

end IntervalSums.Signed.Gram
