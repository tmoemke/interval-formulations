/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReader
public import IntervalSums.GramRationalPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational score at one address

The reported price of a tag needs only the two coarsened counts
and the rank bucket. The finite sum tests each possible tag.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Enumerate TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {w : Z → ℝ} {L : Levels I H}
    (F : PriceData P L w) (z : Z) (T : ℕ → ℚ) (M : ℕ) (τ : Tag n m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

@[macro_inline] def price : ℚ :=
  let l := Raw.bands H m (F.level z) τ.2.1 τ.1
  let c (a : Bool) := (τ.2.2.2.1 a).val /
    (2^(m-(Raw.distance H m (F.level z) τ.2.1 τ.1 a).val/2) / 2^l)
  Raw.reported F τ.1 (2^l) z τ.2.2.1.val (c false) (c true)

@[macro_inline] def cut (i : Fin 3) : Fin (n+1) :=
  ⟨F.cuts i z % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem cut_eq (i : Fin 3) : cut F z i = Rounding.physical P i z := by
  apply Fin.ext
  change F.cuts i z % (n+1) = _
  rw [F.cuts_eq,Rounding.physical_val]
  exact Nat.mod_eq_of_lt (by rw [← Rounding.physical_val]; exact Fin.isLt _)

@[macro_inline] def indicator : Test Tuple :=
  reader (cut F z 1) (F.level z) (fun b => cut F z (if b then 2 else 0)) T M τ

@[macro_inline] def output (m : ℕ) : Test Tuple :=
  Test.total fun t : Tag n m => (indicator F z T M t).times (price F z t)

end IntervalSums.Signed.Gram.Literal

