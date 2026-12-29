/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalOutput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Running the dynamic program from rational data

Scale preprocessing, the annotation checks, prices and reconstruction
all use the supplied tables. The work bound still counts local predicates,
prices, state comparisons and arithmetic as primitives.
-/
namespace IntervalSums.Enumerate.Data
open Protocol Optimization Compact

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 8192

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] [Fintype Z]
    {P : Instance n A S I Z} (d : Data P) (ε : ℚ) (q : Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : Input S) (a : Input A)
    (w : Z → ℚ) (c : Fin n → A → ℚ)
    [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

def solve (d : Data P) (ε : ℚ) (q : Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (s : Input S) (a : Input A) (w : Z → ℚ) (c : Fin n → A → ℚ) : Option (List A) × ℕ :=
  (d.prices ε q hn he he' w).solve (d.units ε q) (ε/2/8) (depth ε) (bits_pos he he') s a c

local notation "result" => d.solve ε q hn he he' s a w c
local notation "wc" => (fun z => (w z : ℝ))
local notation "cc" => (fun i a => (c i a : ℝ))

theorem specified :
    ∃ U : Scale.Reduction n (Scale.scales P) ((ε:ℝ)/2),
      Solved P (Ordinary.integerTable P U) ((ε:ℝ)/2/8) U.H (Scale.digits ((ε:ℝ)/2))
        (labelRules P (ε:=(ε:ℝ)) U wc) s a c result := by
  obtain ⟨U,hU⟩ := d.prepared_eq ε q hn he he'
  let r := result
  have hs : Solved P (d.prepared ε q hn he he').X ((ε/2/8:ℚ):ℝ)
      (d.prepared ε q hn he he').H (bits ε)
      (rules P (d.prepared ε q hn he he').L wc (depth ε)) s a c r :=
    (d.prices ε q hn he he' w).solved _ _ _ (bits_pos he he') s a c
  rw [hU,bits_eq,depth_eq] at hs
  push_cast at hs
  exact ⟨U,hs⟩

/-- The executable result and its visit count refer to the same run. -/
theorem correct :
    ((result).1.elim (¬ ∃ x, P.Accepted x) (fun letters => ∃ x, letters = List.ofFn x ∧
      P.Accepted x ∧ ∀ y, P.Accepted y → P.payoff cc wc y - ε * mass wc ≤ P.payoff cc wc x)) ∧
    ((result).2 : ℝ) ≤ (2:ℝ)^((2*sizeConstant:ℝ)/(ε:ℝ)) *
      (sizeParameter n s.data.length a.data.length (Fintype.card I) 0 : ℝ)^8192 := by
  obtain ⟨U,hD,j,r,f,hf,hs⟩ := d.specified ε q hn he he' s a w c
  rw [hs]
  have hp : 0 < (ε:ℝ) := by exact_mod_cast he
  have hp' : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  exact ⟨execute_correct P U wc cc hD s a j r f hn hp hp' hf,
    compact_work P U wc hD s a j r f hp hp'⟩

end IntervalSums.Enumerate.Data

