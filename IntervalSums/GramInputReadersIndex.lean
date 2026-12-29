/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramModel
public import IntervalSums.GramTurnInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Specializing the grammar to the rational input

The real reduction specifies the tuple type. We compute with the
integer table, rational step and digit count from the input, then
transport the result along their correctness equations.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Signed.Gram

universe u

variable {n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Signed.Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)

set_option quotPrecheck false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

abbrev DataAt (n : ℕ) (A : Type) := (Fin n → A → ℕ) × ℝ × ℕ
abbrev ChoiceAt (P : Instance n A S I Z) (H k : ℕ) (x : DataAt n A) :=
  Decorated.Tuple P x.1 x.2.1 H x.2.2 (TurnRead.rules k)

local notation "V₀" => d.model ε q hn he he'
local notation "raw" => ((d.units ε q, ((ε/8 : ℚ) : ℝ), Signed.Gram.Input.digits ε) : DataAt n A)
local notation "ref" => ((Ordinary.integerTable P V₀, (ε:ℝ)/8, Scale.digits ε) : DataAt n A)

private theorem data_eq : raw = ref := by
  rw [d.units_eq ε q (d.matches ε q hn he he'),Signed.Gram.Input.digits_eq]
  norm_cast

def withData (F : DataAt n A → Type u) (f : ∀ x, F x) : F ref :=
  cast (congrArg F (data_eq d ε q hn he he')) (f raw)

private theorem cast_apply {α : Type} (F : α → Type u) (f : ∀ x, F x)
    {x y : α} (e : x = y) : cast (congrArg F e) (f x) = f y := by
  subst y
  rfl

theorem withData_eq (F : DataAt n A → Type u) (f : ∀ x, F x) :
    withData d ε q hn he he' F f = f ref :=
  cast_apply F f (data_eq d ε q hn he he')

end IntervalSums.TurnRead.Physical.Build.Closed

