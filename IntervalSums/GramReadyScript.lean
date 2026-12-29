/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBinRecord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Checking a proposed endpoint response

Checking visits each supplied slot once. A missing request accepts
without probing, while a present one determines both the position
to read and the required answer.
-/
namespace IntervalSums.Upper.Uniform.Script
open Comparison

variable {U r d : ℕ} {hU : 0 < U}

def agrees (x : Oracle (steps U)) : Option (Probe (steps U) × Reply) → Bool
  | none => true
  | some (p,a) => decide (x p = a)

theorem agrees_iff (x : Oracle (steps U)) (q : Option (Probe (steps U) × Reply)) :
    agrees x q = true ↔ ∀ p a, q = some (p,a) → x p = a := by
  rcases q with _ | ⟨p,a⟩ <;> simp [agrees]

def check (s : Seed U hU) (e : Script U r) (y : Number d) : Bool :=
  decide (∀ i j, agrees (truthful s y) ((e i).val j) = true)

theorem check_iff (s : Seed U hU) (e : Script U r) (y : Number d) :
    check s e y = true ↔ accepts s e y := by
  simp only [check,decide_eq_true_eq,agrees_iff,accepts,Record.holds,Request.holds]

end IntervalSums.Upper.Uniform.Script
