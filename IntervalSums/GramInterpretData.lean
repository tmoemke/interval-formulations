/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramCompile
public import IntervalSums.GramInterpretLaw
public import IntervalSums.Full

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed coefficients on legal derivations

The main tests and the shift constraints are the only positivity
conditions needed when estimating the error of the proxy.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Finset Flow Flow.TreeGram.Automaton Signed Signed.Gram

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

noncomputable section

variable {n k : ℕ} {S A I Z C : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) (m : ℕ)

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)

def legalRanks (ω : Ω) : RankData n V.H :=
  Scale.decoded (Decorated.decode ω.property).choose_spec.2.1

def measurements {J : Type} (L : J → Test Tuple) (ω : Ω) (j : J) : ℝ :=
  (L j).read.value ω.val

def emissionsAt [DecidableEq A] (ω : Ω) (i : Fin n × A) : ℝ :=
  (letter i).value ω.val

variable [Fintype (Legal (base P V k))] (B : C → Test (Choice P V k))

def Admissible (s : Ω → ℝ) : Prop :=
  (∑ ω, s ω) = 1 ∧ Positive s (measurements P V B) ∧
    ∀ (t : Fin (n+1)) (h : ℕ), h ≤ V.H+1 →
      ShiftInequalities s (fun ω => TurnRead.rank ω.val t) V.H h (Full.cap m)

end
end IntervalSums.TurnRead.Physical.Build
