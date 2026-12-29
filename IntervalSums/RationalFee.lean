/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalNames

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational inputs and local shift penalties

Only evaluations of the input scores at rational arguments in the
unit square are required. The height table is indexed by address,
and stores the transformed scale for that address.
-/
namespace IntervalSums.Enumerate
open Finset

variable {n H : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}

structure PriceData (P : Instance n A S I Z) (L : Levels I H) (w : Z → ℝ) where
  level : Z → ℕ
  cuts : Fin 3 → Z → ℕ
  weight : Z → ℚ
  scale : Z → ℚ
  score : Z → ℚ → ℚ → ℚ
  level_eq : level = RankData.level P L
  cuts_eq : cuts = Rounding.cuts P
  weight_eq : (fun z => (weight z : ℝ)) = w
  scale_eq : ∀ z, (scale z : ℝ) = L.scale (P.addr z).index
  score_eq : ∀ z x y, x ∈ Set.Icc (0:ℚ) 1 → y ∈ Set.Icc (0:ℚ) 1 →
    (score z x y : ℝ) = (P.addr z).score.eval x y

namespace PriceData

def directional (H h K r : ℕ) (dir : Bool) (q : ℚ) : ℚ :=
  ∑ i ∈ range K, if Shift.Records H h K r dir (i+1) then 2^((i+1)/2) / q else 0

def fee (H h K : ℕ) (u : Fin (2^K)) (q : ℚ) : ℚ :=
  36 * (1/q + directional H h K (u.val * 2^h) false q +
    directional H h K (u.val * 2^h) true q)

theorem directional_eq (H h K r : ℕ) (dir : Bool) (q : ℚ) :
    (directional H h K r dir q : ℝ) = Shift.charge H h K r dir q := by
  simp [directional,Shift.charge,Shift.invRes,Rat.cast_sum,apply_ite Rat.cast]

theorem fee_eq (H h K : ℕ) (u : Fin (2^K)) (q : ℚ) :
    (fee H h K u q : ℝ) = Turns.fee H h K u q := by
  simp [fee,Turns.fee,Shift.penalty,directional_eq]

variable (D : PriceData P L w) [Fintype Z]

def coords : Coordinates P L w :=
  coordinates D.level D.cuts D.weight D.level_eq D.cuts_eq D.weight_eq

def localFee (m h lo hi : ℕ) (u : Fin (2^Full.cap m)) : ℚ :=
  ∑ z, if D.level z = h ∧ lo ≤ D.cuts 1 z ∧ D.cuts 1 z ≤ hi then
    |D.weight z| * fee H h (Full.cap m) u (2^m) else 0

theorem localFee_eq (m h lo hi : ℕ) (u : Fin (2^Full.cap m)) :
    (D.localFee m h lo hi u : ℝ) = Turns.localFee P L w m h lo hi u := by
  rw [localFee,Rat.cast_sum,Turns.localFee]
  refine sum_congr rfl fun z _ => ?_
  have hw : (D.weight z : ℝ) = w z := congrFun D.weight_eq z
  have hc : D.cuts 1 z = (P.addr z).cut.val := by rw [D.cuts_eq]; rfl
  rw [D.level_eq,hc]
  split <;> simp [fee_eq,hw]

end PriceData
end IntervalSums.Enumerate
