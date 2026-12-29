/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The combinatorial input for the parity construction -/

namespace IntervalSums.Lower
open Finset

/-- An absolute fraction of the variables suffices for expansion.
The same system violates at least a quarter of its equations on each assignment. -/
def ExpandingSystemExists : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, 6 ≤ N →
    ∃ (I : Fin (64 * N) → Finset (Fin N)) (c : Fin (64 * N) → Bool),
      (∀ e, (I e).card = 3) ∧
      (∀ J : Finset (Fin (64 * N)), D * J.card ≤ N →
        J.card ≤ 2 * (univ.filter fun i => Odd (J.filter fun e => i ∈ I e).card).card) ∧
      (∀ z : Fin N → Bool, 64 * N ≤ 4 *
        (univ.filter fun e => decide (Odd ((I e).filter fun i => z i).card) ≠ c e).card)

end IntervalSums.Lower
