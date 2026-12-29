/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInput
public import IntervalSums.GramProgram
public import IntervalSums.EnumerateTurnData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the grammar alphabets from rational tables

The specification uses the reduced scale and the real accuracy.
The enumeration only reads the rational preparation and decisions
of the given finite automaton.
-/
namespace IntervalSums.Signed.Gram.Input
open Enumerate TurnRead Scale.Rational

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {μ : I → ℝ} (d : Gram.Input P μ) (ε : ℚ) (q : Enumerate.Input I)
    {V : Scale.Reduction n (Scale.scales P) (ε:ℝ)} (h : Matches (d.plan ε q) V)
    (k : ℕ) (he : 0 < ε) (he' : ε ≤ 1)

def digits (ε : ℚ) := bits (2*ε)

theorem digits_eq (ε : ℚ) : digits ε = Scale.digits ε := by
  rw [digits,bits_eq]
  push_cast
  ring_nf

theorem digits_pos (he : 0 < ε) (he' : ε ≤ 1) : 0 < digits ε := by
  rw [digits_eq]
  exact Scale.digits_pos (by exact_mod_cast he) (by exact_mod_cast he')

include h he he' in
@[macro_inline] def vertices (s : Enumerate.Input S) :
    Fintype (Grammar.Nodes n V.H (Scale.digits ε) k S) := by
  rw [← h.height,← digits_eq]
  exact Turn.vertices n (d.plan ε q).height k (digits_pos ε he he') s

include h in
@[macro_inline] def root [DecidablePred P.initial] [DecidablePred P.final] :
    DecidablePred (base P V k).root := by
  unfold base
  rw [← h.height,← d.units_eq ε q h,← digits_eq,
    show (ε:ℝ)/8 = ((ε/8 : ℚ):ℝ) by norm_cast]
  exact Turn.root P (d.units ε q) (ε/8) k

include h he he' in
@[macro_inline] def choices [DecidableEq S] [∀ i s a v, Decidable (P.transition i s a v)]
    (s : Enumerate.Input S) (a : Enumerate.Input A) :
    Fintype (Choice P V k) := by
  unfold Choice
  rw [← h.height,← d.units_eq ε q h,← digits_eq,
    show (ε:ℝ)/8 = ((ε/8 : ℚ):ℝ) by norm_cast]
  exact Turn.transitions P (d.units ε q) (ε/8) k (digits_pos ε he he') s a

end IntervalSums.Signed.Gram.Input
