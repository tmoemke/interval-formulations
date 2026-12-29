/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReadersIndex
public import IntervalSums.GramReadyClosed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Header tests at the computed grammar indices
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.Position
open Signed.Gram

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {n m k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Signed.Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (T : ℕ → ℕ → ℚ)

local notation "Tuple" => TurnRead.Choice P (d.model ε q hn he he') k
local notation "At" => ChoiceAt P (d.plan ε q).height k

def ordinaryInput {M : ℕ} : Full n m M Tuple :=
  withData d ε q hn he he' (fun x => Full n m M (At x)) (fun _ => ordinary T)

def compressedInput (M : ℕ) : Coded n m Tuple :=
  withData d ε q hn he he' (fun x => Coded n m (At x)) (fun _ => compressed T M)

theorem ordinaryInput_eq {M : ℕ} :
    (ordinaryInput d ε q hn he he' T : Full n m M Tuple) = ordinary T := by
  rw [ordinaryInput,withData_eq]

theorem compressedInput_eq (M : ℕ) :
    (compressedInput d ε q hn he he' T M : Coded n m Tuple) = compressed T M := by
  rw [compressedInput,withData_eq]

end IntervalSums.TurnRead.Physical.Build.Closed.Position
