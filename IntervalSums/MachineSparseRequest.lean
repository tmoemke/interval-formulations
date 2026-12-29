/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSparsePrint
public import IntervalSums.MachineGramBudgetBranches

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The ordinary printer for sparse endpoint sets -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram TurnRead.Physical.Build.Closed TurnRead.Physical Mixed Upper

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
noncomputable section

namespace Request
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n)
    [Fintype I] [Fintype A] [Fintype S] [Fintype Z]

variable [Nonempty I] [DecidableEq S] [DecidableEq A] [DecidableEq Z] [DecidableEq I]
    [DecidablePred p.P.initial] [DecidablePred p.P.final]
    [∀ j s a t, Decidable (p.P.transition j s a t)]

theorem anchor_formulation (hμ : ∀ i, 0 ≤ p.μ i) (ν : I → ℝ) (r : Mixed.Exponent)
    (hν : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1) (hn : 2 ≤ n)
    (hd : p.direct = true) (hw : p.weighted = true)
    (ha : AnchorCase (heights p.P p.model p.μ hμ true) ν r p.m p.directOrder) :
    Approx (fun z => (p.P.addr z).index) ν r p.ε (jointHull p.P) (p.matrix hμ).region ∧
      ((p.matrix hμ).size : ℝ) ≤ p.countBound := by
  have hnN : n ≤ p.N := le_max_left ..
  have hQ : 1 ≤ 1/(p.ε:ℝ) :=
    (one_le_div (by exact_mod_cast p.he)).mpr (by exact_mod_cast p.h1)
  have hh := anchor_print p.d p.ε p.qs p.hn p.he p.h1 hμ p.ss p.aa p.power ν r hn hnN
    (by unfold N; omega) (by unfold N; omega) (by unfold N; omega) (by unfold N; omega)
    hν hs hd hw ha
  exact ⟨hh.1,hh.2.trans (cap_budget p.power.real _ (hn.trans hnN) hnN hQ)⟩

end Request
end
end IntervalSums.Machine.GramLP
