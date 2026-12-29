/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Gram
public import IntervalSums.JointLPDefinition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A joint lift with explicit rational rows from Gram entries

The legal objects may be arbitrary derivations. In particular an individual
slack among their coordinates may be negative. Nonnegativity is imposed
only on the aggregate records of the lift.
-/
namespace IntervalSums.Signed.Gram
open Finset Mixed

variable {n : ℕ} {S A I Z C Ω : Type} [Fintype A] [Fintype Z] [Fintype C]
    [DecidableEq A] [DecidableEq Z] [DecidableEq C]

def region [Fintype Ω] (M : Ω → C → ℝ) (Y : Ω → axes n A Z → ℝ) :
    Set (((Fin n × A) → ℝ) × (Z → ℝ)) :=
  {z | projects M Y (Sum.elim z.1 z.2)}

variable [Fintype Ω] (M : Ω → C → ℝ) (Y : Ω → axes n A Z → ℝ)
    (F : Ω → Fields C (axes n A Z) → ℚ)
    (hf : ∀ ω i, (F ω i : ℝ) = pack 1 (M ω) (Y ω) i)
    (G : Fields C (axes n A Z) → Fields C (axes n A Z) → ℚ)
    (hg : ∀ i j, G i j = ∑ ω, F ω i * F ω j)

include hf hg in
theorem linear (e : Fin n × A → ℝ) (v : Z → ℝ) :
    (e,v) ∈ region M Y ↔
      ∃ w : Aux C (axes n A Z) → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, pack 1 w (Sum.elim e v) j * (row G i j : ℝ) = 0 :=
  formulation_rat M Y F hf G hg _


omit [DecidableEq A] [DecidableEq Z] [DecidableEq C] in
theorem inequalities (n : ℕ) (A Z C : Type) [Fintype A] [Fintype Z] [Fintype C] :
    Fintype.card (Aux C (axes n A Z)) = Fintype.card C +
      2 * (Fintype.card C + (n * Fintype.card A + Fintype.card Z) + 1) := by
  simp [axes,two_mul]

variable [Fintype I] [Nonempty I] (P : Instance n A S I Z)
    {μ : I → ℝ} {p : Exponent} {ε budget : ℝ}

include hf hg in
theorem jointLP
    (ha : Approx (fun z => (P.addr z).index) μ p ε (jointHull P) (region M Y))
    (hb : ((Fintype.card C + 2 * (Fintype.card C +
        (n * Fintype.card A + Fintype.card Z) + 1) : ℕ) : ℝ) ≤ budget) :
    JointLP P μ p ε budget := by
  refine ⟨Aux C (axes n A Z),inferInstance,?_,fun i j => (row G i j : ℝ),region M Y,ha,
    linear M Y F hf G hg⟩
  rw [inequalities]
  exact hb

end IntervalSums.Signed.Gram
