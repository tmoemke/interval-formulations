/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorUniform
public import IntervalSums.MachineVectorFinite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Both inclusions for the printed network formulations

The original coordinates are all arc marginals, including the one at
the dummy step. The machine lists one projection row per address. The
first theorem covers fixed rational weights and a finite exponent.
The second gives a single tape for all norms and all positive weights.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal CutPaths Words Mixed Layered

noncomputable def unit {G : Type} {n : ℕ} (j : Fin (n+1)) (g : G) : Marginal G n :=
  fun k v => if j = k then incidence (fun _ => g) k v else 0

theorem unit_sum {G : Type} {n : ℕ} (s : Fin (n+1) → G) :
    ∑ j, unit j (s j) = incidence s := by
  classical
  funext k v
  simp [unit,Finset.sum_apply,incidence_eq]

variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)
    [Fintype I] [Fintype C] [Fintype G] [Fintype D]
    [DecidableEq C] [DecidableEq V] [Nonempty I]

def Good {B : ℕ} (s : Sparse V G C D p.u B n) (μ : I → ℝ) (r : Exponent) : Prop :=
  Approx p.X.query μ r p.ε
    (convexHull ℝ (Set.range fun y => (incidence (p.P.arc y), (p.X.build p.ε).actual y)))
    (s.projection unit)

variable [Fintype Y]

theorem maximum_good (μ : I → ℝ) (r : Exponent) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) :
    Good p (maximum p) μ r := by
  have he : (0:ℝ) < p.ε := by exact_mod_cast p.positive
  have hw := exact_spec p (exactRows p) Records.complete (Records.length ..)
  have hl := (CutParameters.resolution_error he).trans (show (p.ε:ℝ)/4 ≤ p.ε by linarith)
  unfold Good maximum
  rw [uniform,p.P.uniform_eq _ _ _ p.reads (fun y => incidence (p.P.arc y)) unit
    (fun y => unit_sum _)]
  exact CutVector.approximation_uniform _ _ _
    ((p.X.build p.ε).passing_error (uniformTable p) hl)
    (fun x => x.property) he.le hμ hs r hw

variable [Nonempty C]

theorem average_good (μ : I → ℚ) (q : ℕ) (r : Exponent)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hq : 0 < q) (hr : Anchor.AtMost q r) :
    Good p (average p μ q) (fun i => (μ i : ℝ)) r := by
  have he := p.positive
  have hr' := p.Z.represents p.X p.label p.models p.ε
  have hh := CutConstruct.finite (p.X.build p.ε) p.P p.label p.reads
    (fun y => incidence (p.P.arc y)) unit (fun y => unit_sum _) μ hμ hs hq hr he
    (CutParameters.resolution_error (by exact_mod_cast he))
  unfold Good average
  rw [averaged _ _ _ _ _ _ (by positivity)]
  unfold F VectorBudget.finiteWidth finiteTable Signed.prepared Signed.u
  rw [CutDyadic.height_eq,CutDyadic.resolution_eq,hr'.levels,p.models.left,p.models.right]
  exact hh.2

end IntervalSums.Machine.VectorLP
