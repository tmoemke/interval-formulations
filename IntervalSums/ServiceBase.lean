/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Flow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Serving intervals at integral capacities

Positions are numbered from 1 to n, and requests are (a i,b i].
-/

namespace IntervalSums.Service
open Finset
noncomputable section

variable {I : Type} [Fintype I]

def bit (v : Bool) : ℝ := if v then 1 else 0

def load (a b : I → ℕ) (y : I → Bool) (j : ℕ) : ℝ :=
  ∑ i, if a i < j ∧ j ≤ b i then bit (y i) else 0

def Fits (n : ℕ) (a b : I → ℕ) (u : ℕ → ℕ) (y : I → Bool) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → load a b y j ≤ u j

end
end IntervalSums.Service
