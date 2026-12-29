/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramWork
public import IntervalSums.GramTurnInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Pre-filter cost of the rational grammar alphabets

Use the visit counters of precisely the enumerations in `Input.vertices`
and `Input.choices`, including all failed `judge` tests before filtering.
Unlike the older compact optimizer the printer uses the accuracy directly.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Enumerate Grammar Upper Upper.NamedKey.GridFit

set_option maxRecDepth 8192
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096

variable {B N n : ℕ} {S A I Z : Type} [Fintype I] [Fintype S] [Fintype A]
    [Fintype Z] [DecidableEq S] {P : Instance n A S I Z} {μ : I → ℝ}
    [∀ i s a v, Decidable (P.transition i s a v)]
    (d : Gram.Input P μ) (ε : ℚ) (q : Enumerate.Input I) (he : 0 < ε) (he' : ε ≤ 1)
    (s : Enumerate.Input S) (a : Enumerate.Input A)

def grammarVisits (k : ℕ) :=
  (Turn.sources n (d.plan ε q).height k (Input.digits_pos ε he he') s).visits +
  (Turn.tuples (Turn.judge (H := (d.plan ε q).height) P (d.units ε q) (ε/8) k)
    (Input.digits_pos ε he he') s a).visits

theorem grammar_le {V : Scale.Reduction n (Scale.scales P) (ε:ℝ)}
    (h : Scale.Rational.Matches (d.plan ε q) V)
    (r : Resources B P V (height 17 (1/(ε:ℝ)))) (hp : 0 < N)
    (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hb : (Enumerate.budget N ε)^2 ≤ B) :
    Within B (grammarVisits d ε q he he' s a (memoryAt ε)) 269 := by
  have hB := r.large
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have he₂ := Nat.le_self_pow (by decide : 2 ≠ 0) (Enumerate.budget N ε) |>.trans hb
  have ht : 2^(165388 * 2^Optimization.exponent ε) ≤ B :=
    (Nat.le_mul_of_pos_left _ hp).trans he₂
  have hN : N ≤ B := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans he₂
  have hD : 2^Input.digits ε ≤ B := by
    rw [Input.digits_eq]
    have hw : (2:ℝ)^Scale.digits ε ≤ 2^Optimization.exponent ε := by
      refine (Scale.digits_bound he₀ he₁).le.trans ?_
      rw [div_le_iff₀ he₀]
      exact le_trans (by norm_num : (32:ℝ) ≤ 2^19) (Optimization.resolution_bound he₀)
    have hu : 2^Optimization.exponent ε ≤ B :=
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 165388)).trans (Nat.lt_two_pow_self.le.trans ht)
    exact (by exact_mod_cast hw : 2^Scale.digits ε ≤ 2^Optimization.exponent ε).trans hu
  have hB' : B+2 ≤ B^2 := by nlinarith
  have hh : (d.plan ε q).height ≤ B := h.height.trans_le r.height
  have hl := r.length
  have p : Enumerate.Parameters n (d.plan ε q).height (Input.digits ε)
      (Optimization.exponent ε) (B^2) :=
    ⟨by omega,by omega,le_trans (by omega : _ ≤ B^2) (Nat.le_self_pow (by decide) _),
      by omega,by omega⟩
  have hs' : s.data.length ≤ B^2 := s.read.length.trans_le ((hs.trans hN).trans (by omega))
  have ha' : a.data.length ≤ B^2 := a.read.length.trans_le ((ha.trans hN).trans (by omega))
  have hk : 2^memoryAt ε ≤ B^2 := by
    rw [memoryAt,Size.memory,pow_add,pow_two]
    exact Nat.mul_le_mul r.marks r.turns
  have hv := (Turn.sources_fit (Input.digits_pos ε he he') s p hs' hk).cost
  have hx := (Turn.tuples_fit (Turn.judge P (d.units ε q) (ε/8) (memoryAt ε))
    (Input.digits_pos ε he he') s a p hs' ha' hk).cost
  rw [← pow_mul] at hv hx
  exact Within.add r.toAllowance.two hv hx

end IntervalSums.Signed.Gram.ReaderCost
