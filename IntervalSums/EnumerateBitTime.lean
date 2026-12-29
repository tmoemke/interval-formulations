/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateOperands
public import IntervalSums.RationalBitTime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit-cost allowance with a shared table and unreduced products

The arithmetic operation count is unchanged. The cost per operation
uses the larger budget for products before cancellation, including
cross products from comparisons and the two partial objective sums.
-/
namespace IntervalSums.Enumerate.Data

def cachedBits (N n b k i z : ℕ) :=
  N + (operandBits n b k i z + operandBits n b k i z)

set_option maxRecDepth 4096

theorem cachedBits_le {N n b k i z r : ℕ} (hN : 1024 ≤ N) (hn : n ≤ N)
    (hb : b ≤ N) (hi : i ≤ N) (hz : z ≤ N) (hk : Within N k r) :
    Within N (cachedBits N n b k i z) (2*r+2048) :=
  Within.raise (by omega) (Within.add (by omega) (Within.one (le_refl N))
    (product_within hN hn hb hi hz hk)) (by omega)

theorem cachedBits_cover {N n b k i z : ℕ} :
    storageBits n b k i z ≤ cachedBits N n b k i z := by
  unfold cachedBits operandBits
  omega

theorem cachedBits_operand {N n b k i z m H : ℕ} (hm : m ≤ 20+b) (hh : H ≤ heightBits b i) :
    operand N n b i z k m H ≤ cachedBits N n b k i z := by
  have hc : gridBits b z m ≤ gridBits b z (20+b) := by
    unfold gridBits gridBase resolutionBits Full.cap
    gcongr
  have ht : indexBits H m ≤ indexBits (heightBits b i) (20+b) := by
    unfold indexBits Full.cap
    gcongr
  unfold cachedBits operandBits operand
  omega

theorem cachedBits_products {N n b k i z : ℕ} {x y : ℚ}
    (hx : Bits (operandBits n b k i z) x) (hy : Bits (operandBits n b k i z) y) :
    Products (cachedBits N n b k i z) x y := by
  have h := hx.products hy
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_left (operandBits n b k i z + operandBits n b k i z) N)
  exact ⟨h.nn.trans_le ht,h.dd.trans_le ht,h.nd.trans_le ht,h.dn.trans_le ht,
    h.plus.trans_le ht,h.minus.trans_le ht⟩

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 16384

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] [Fintype Z]
    {P : Instance n A S I Z} (d : Data P) (ε : ℚ) (q : Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : Input S) (a : Input A)
    (w : Z → ℚ) (c : Fin n → A → ℚ)
    [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

local notation "N₁" => length n s.data.length a.data.length q.data.length (Fintype.card Z)
local notation "wc" => (fun z => (w z : ℝ))
local notation "cc" => (fun i a => (c i a : ℝ))

local notation "out" => d.cached ε q hn he he' s a w c

variable (b r degree : ℕ)

local notation "B₁" => cachedBits (N₁+b) n b ((N₁+b)^r) q.data.length (Fintype.card Z)

theorem cached_bit_time (h : d.Size ε b) (hor : d.Oracle b ((N₁+b)^r) q.data.length)
    (hw : ∀ z, Bits b (w z)) (hc : ∀ i a, Bits b (c i a)) :
    ((out).1.elim (¬ ∃ x, P.Accepted x) (fun letters => ∃ x, letters = List.ofFn x ∧
      P.Accepted x ∧ ∀ y, P.Accepted y → P.payoff cc wc y - ε * mass wc ≤ P.payoff cc wc x)) ∧
    Storage (d:=d) (ε:=ε) q hn he he' s a w c B₁ ∧
    scoreBits b q.data.length ≤ (N₁+b)^500 ∧
    B₁ ≤ (N₁+b)^(2*r+2048) ∧
    (charge (out).2 B₁ degree : ℝ) ≤
      (2:ℝ)^((165388*2^20*(exponentBound r degree:ℝ))/(ε:ℝ)) *
      (↑(N₁+b):ℝ)^exponentBound r degree := by
  let N := N₁ + b
  have hN : 1024 ≤ N := by unfold N length; omega
  have hn' : n ≤ N := by unfold N length; omega
  have hb : b ≤ N := by unfold N length; omega
  have hi : q.data.length ≤ N := by unfold N length; omega
  have hz : Fintype.card Z ≤ N := by unfold N length; omega
  have hk : Within N (N^r) r := le_rfl
  have hop : Within N B₁ (2*r+2048) :=
    cachedBits_le hN hn' hb hi hz hk
  refine ⟨(d.cached_time ε q hn he he' s a w c).1,?_,score_within hN hb hi,hop,?_⟩
  · exact h.fits q hn he he' s a w c hor hw hc cachedBits_cover
  · rw [d.cached_eq]
    have hs := d.operations ε q hn he he' s a w c (N:=N) (Nat.le_add_right _ _)
    have hR : N ≤ budget N ε := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hp : 0 < (ε:ℝ) := by exact_mod_cast he
    have hp' : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
    exact Within.real hp hp' (charge_le (by omega) hs (within_lift hR hop) degree)

end IntervalSums.Enumerate.Data

