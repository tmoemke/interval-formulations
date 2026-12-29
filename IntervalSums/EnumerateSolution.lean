/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateWord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness of enumeration and rational optimization
-/
namespace IntervalSums.Enumerate
open Protocol Ordinary Optimization

set_option synthInstance.maxSize 4096
set_option maxRecDepth 3000

variable {n : ℕ} {S A I Z : Type} [DecidableEq S] [Fintype I] [Fintype Z]
    (P : Instance n A S I Z) {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))
    (w : Z → ℝ) (c : Fin n → A → ℝ)

variable (hD : 0 < Scale.digits (ε/2)) (s : Input S) (a : Input A)
    (judge : Test P (integerTable P U) (ε/2/8) U.H (Scale.digits (ε/2)) (Compact.labelRules P U w))
    (roots : Roots P (integerTable P U) (ε/2/8) U.H (Scale.digits (ε/2)) (Compact.labelRules P U w))
    (f : Compact.Tuple P U w → ℚ)

theorem word_correct (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : ∀ t : Compact.Tuple P U w, ((f t : ℚ) : ℝ) = Decorated.output c t) :
    (word hD s a judge roots f).elim (¬ ∃ x, P.Accepted x) (fun x => P.Accepted x ∧
      ∀ y, P.Accepted y → P.payoff c w y - ε * mass w ≤ P.payoff c w x) := by
  have hu := Scale.certified P U (by positivity : 0 < ε/2) (by linarith)
  unfold word
  cases h : (run hD s a judge roots f).answer with
  | none =>
    have hh := (run_none hD s a judge roots f).mp h
    change ¬ ∃ x, P.Accepted x
    rintro ⟨x,hx⟩
    obtain ⟨X,hX⟩ := feasible_ranks hu hx
    obtain ⟨z,hz,_⟩ := Compact.realize P U w c hn he he' hX
    exact hh ⟨z,hz⟩
  | some z =>
    obtain ⟨t,q⟩ := z
    obtain ⟨ht,hq,hmax⟩ := run_optimal hD s a judge roots f h
    obtain ⟨x,X,hx,hv,hemit⟩ := Compact.legal_value P U w c hn ht
    rw [show (some (t,q)).bind (fun z => extract z.1) = some x from extract_eq hemit]
    refine ⟨hx.1,hx.approximation w c hn he hu (resolution_bound he) ?_⟩
    intro y Y hy
    obtain ⟨z,hz,heq⟩ := Compact.realize P U w c hn he he' hy
    rw [heq,hv,← score_eq t hf,← score_eq z hf,hq]
    exact add_le_add_left (Rat.cast_le.mpr (hmax _ hz)) _

end IntervalSums.Enumerate
