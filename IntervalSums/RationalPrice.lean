/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact prices for candidate tags

The rational local price agrees with the decorated grammar on every
candidate tag. No validity test or reconstruction of a tree is required.
-/
namespace IntervalSums.Enumerate.PriceData
open Finset Geometry

variable {n H : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)


open Protocol
variable [Fintype Z]

def income (m e l r : ℕ) (f : Prices.Report) : ℚ :=
  ∑ z, D.weight z * ∑ k ∈ range (Full.cap m), ∑ p, D.bill m e l r f z k p

theorem income_eq (m e l r : ℕ) (f : Prices.Report) :
    (D.income m e l r f : ℝ) = Prices.income P L w m e l r f := by
  simp only [income,Prices.income,Rat.cast_mul,Rat.cast_sum,D.bill_eq]
  refine sum_congr rfl fun z _ => ?_
  rw [show (D.weight z : ℝ) = w z from congrFun D.weight_eq z]

def charge (m e l r : ℕ) (f : Prices.Report) (u : Fin (2^Full.cap m)) : ℚ :=
  D.income m e l r f - D.localFee m e l r u

theorem charge_eq (m e l r : ℕ) (f : Prices.Report) (u : Fin (2^Full.cap m)) :
    (D.charge m e l r f u : ℝ) = Prices.charge P L w m e l r f u := by
  rw [charge,Rat.cast_sub,D.income_eq,D.localFee_eq,Prices.charge]

def price (m e l u : ℕ) (b : Tag n m) : ℚ :=
  D.charge m e l (u-1) (report b e) (Turns.memory _ b.2.2.val)

theorem price_eq (m e l u : ℕ) (b : Tag n m) :
    (D.price m e l u b : ℝ) = (Protocol.rules P L w m).price e l u b :=
  D.charge_eq m e l (u-1) (report b e) (Turns.memory _ b.2.2.val)


end IntervalSums.Enumerate.PriceData
