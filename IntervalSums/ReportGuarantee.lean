/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportBranches
public import IntervalSums.ReportRateChoice
public import IntervalSums.MixedMachine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The LP, the one-objective grammar and the recovered solution
The sign of the penalty is important. A witness for the smaller capacities
may pay twice the failure budget in the lower estimate. -/
namespace IntervalSums.ReportRaw.Raw
open MixedService Machine MixedTransfer CutCommonWord Adaptive.Cap
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {V G I : Type} {n : ℕ} [Fintype I] (p : Raw V G I n)
  {c : ℕ} (hc : 0 < c) [DecidableEq I]

def problem (c : ℕ) := p.X.problem (c*Adaptive.height n)
def printed (r : Mixed.Exponent) (hc : 0 < c) :=
  let q := p.selectedQ r
  (p.instanceOf q c hc).form q (p.reportGraph q) (p.budget q)

def projection (r : Mixed.Exponent) (hc : 0 < c) :=
  let q := p.selectedQ r
  (p.instanceOf q c hc).polytope q (p.reportGraph q) (p.budget q)

def Sandwich [Nonempty I] (r : Mixed.Exponent) (hc : 0 < c) :=
  let Y := p.problem c
  let R := p.projection r hc
  Mixed.Covers id p.μR r p.ε (Y.hull Y.inner) R ∧
  Mixed.Covers id p.μR r p.ε R (Y.hull Y.outer)

def Slack (c : ℕ) (η : ℝ) :=
  0 ≤ η ∧ η ≤ 1 ∧ ∀ j, 1 ≤ j → j ≤ n → ((c*Adaptive.height n : ℕ) : ℝ) ≤ η * p.X.u j

abbrev task (hc : 0 < c) := (p.instanceOf 1 c hc).task (p.reportGraph 1)

def Penalties (hc : 0 < c) :=
  let Y := p.problem c
  let a := p.task hc
  let H := Grammar.total (penalized a.values p.μR) (A := Letter G n (p.bits 1))
  (∀ w, Valid a.grammar w → w.1.length ≤ n+n+Fintype.card I ∧
    ∃ y, Y.outer y ∧ H w ≤ MixedTransfer.objective Y p.μR y + (p.ε:ℝ)/4) ∧
  (∀ y, Y.inner y → ∃ w, Valid a.grammar w ∧ MixedTransfer.objective Y p.μR y - 3*(p.ε:ℝ)/4 ≤ H w)

variable [Nonempty I]
omit [DecidableEq I] [Nonempty I] in
theorem positive_error : (0:ℝ) < p.ε := by exact_mod_cast p.pos

theorem penalties : p.Penalties hc := by
  let a := p.task hc
  have t : Realizes (p.problem c) a.values a.grammar p.μR p.ε 1 :=
    MixedPivot.short_realizes a.C.B a.C.X a.C.P a.C.ε a.C.T a.book.deck 1 a.C.μ p.X.positive rfl p.positive_error (p.good 1)
  obtain ⟨g,b⟩ := t.penalty (fun i => (p.posR i).le) p.normalized p.positive_error.le
  exact ⟨fun w h => ⟨MixedPivot.short_steps a.C.B a.C.X a.C.P a.C.ε a.C.T a.book.deck 1 h, g w h⟩,b⟩

theorem solution (η : ℝ) (s : p.Slack c η) : (p.task hc).guarantee η :=
  (p.task hc).correct ⟨p.X.positive,rfl,p.positive_error,p.good 1,
    fun i => (p.posR i).le,p.normalized,s.1,s.2.1,s.2.2⟩

variable [Fintype G]

theorem formulation (r : Mixed.Exponent) : p.Sandwich r hc := by
  letI : Fintype (p.instanceOf (p.selectedQ r) c hc).G := inferInstanceAs (Fintype G)
  letI : Nonempty (p.instanceOf (p.selectedQ r) c hc).I := inferInstanceAs (Nonempty I)
  exact (p.instanceOf (p.selectedQ r) c hc).formulation _ (p.reportGraph _) (p.budget _)
    rfl p.positive_error (p.good _) (p.budget_eq _) p.posR p.normalized (p.admissible r)

theorem original (r : Mixed.Exponent) (η : ℝ) (s : p.Slack c η) :
    let Y := p.problem c
    (retain η '' Y.hull Y.outer ⊆ Y.hull Y.inner) ∧ p.Sandwich r hc :=
  ⟨p.X.thin_hull s.1 s.2.1 s.2.2,p.formulation hc r⟩

end
end IntervalSums.ReportRaw.Raw
