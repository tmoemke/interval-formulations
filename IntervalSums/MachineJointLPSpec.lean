/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointLPInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar semantics on the two expanded networks

The printed adjacency table incorporates the start and end conditions.
In the uniform branch it drops all arcs of positive charge. In the
finite branch it retains all locally compatible arcs.
-/

namespace IntervalSums.Machine.JointLP.Extra
open Words CutPaths CutGraph CutLocal VectorLP Layered Mixed CutCompose

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 65536
noncomputable section

variable {V G Y C I D A S J Z : Type} {n : ℕ}
    (a : Extra V G S J Z n) (p : Signed V G Y C I D A n)
    [Fintype I] [Fintype C] [DecidableEq C]

theorem finite_eq (B : ℕ) (T : Tables C I) (μ : I → ℚ) (δ : ℚ) (hd : 0 < δ) :
    a.scalar p B T μ δ = CutJoint.scalar (p.P.expand B) Prod.fst a.W := by
  have h : (program p B T μ δ).net.Usable = (p.P.expand B).Usable := by
    funext j e
    simp only [usable,hd.ne',false_implies,and_true]
  unfold scalar CutJoint.scalar
  rw [h]
  rfl

theorem uniform_eq (B : ℕ) (T : Tables C I) :
    a.scalar p B T (fun _ => 1) 0 = CutJoint.scalar (p.P.passing B T) Prod.fst a.W := by
  have h : (program p B T (fun _ => 1) 0).net.Usable = (p.P.passing B T).Usable := by
    funext j e
    rw [usable]
    apply propext
    simp only [zero_iff, Usable,Base.passing,true_implies]
    tauto
  unfold scalar CutJoint.scalar
  rw [h]
  rfl

variable [Fintype G] [Nonempty I] [Fintype D]

def hull := convexHull ℝ (Set.range fun y =>
  ((incidence (p.P.arc y),a.W.value (p.P.arc y)), (p.X.build p.ε).actual y))

def Good (B : ℕ) (T : Tables C I) (ω : I → ℚ) (δ : ℚ) (μ : I → ℝ) (r : Exponent) : Prop :=
  Approx p.X.query μ r p.ε (a.hull p)
    (CutCompose.project (((program p B T ω δ).out unit).comp (CutJoint.curry _ n)) δ
      (jointHull (a.scalar p B T ω δ)))

variable [Fintype Y]

theorem maximum_good (μ : I → ℝ) (r : Exponent) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) :
    a.Good p (U p) (uniformTable p) (fun _ => 1) 0 μ r := by
  have he : (0:ℝ) < p.ε := by exact_mod_cast p.positive
  have hw := exact_spec p (exactRows p) Records.complete (Records.length ..)
  have hl := (CutParameters.resolution_error he).trans (show (p.ε:ℝ)/4 ≤ p.ε by linarith)
  unfold Good hull
  rw [a.uniform_eq,VectorLP.read,if_pos rfl]
  have hx := CutJoint.passing p.P a.W (U p) (uniformTable p) 0 ((0:ℚ):ℝ)
    (by simp) p.label p.reads (fun y => incidence (p.P.arc y)) unit (fun y => unit_sum _)
  unfold CutJoint.read at hx
  erw [hx]
  exact CutVector.approximation_uniform _ _ _
    ((p.X.build p.ε).passing_error (uniformTable p) hl)
    (fun x => x.property) he.le hμ hs r hw

variable [Nonempty C]

theorem average_good (μ : I → ℚ) (q : ℕ) (r : Exponent)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1) (hq : 0 < q) (hr : Anchor.AtMost q r) :
    a.Good p (F p q) (finiteTable p μ q) μ ((p.ε/4)^q) (fun i => (μ i : ℝ)) r := by
  have he := p.positive
  have hd : 0 < (p.ε/4)^q := by positivity
  have hr' := p.Z.represents p.X p.label p.models p.ε
  have he' : (0:ℝ) < p.ε := by exact_mod_cast he
  have hs' : ∑ i, (μ i : ℝ) = 1 := by exact_mod_cast hs
  have hw := (CutConstruct.witnesses (p.X.build p.ε) μ hμ hd).2
  rw [hs',mul_one] at hw
  unfold Good hull
  rw [a.finite_eq _ _ _ _ _ hd,VectorLP.read,if_neg hd.ne']
  have hx := CutJoint.averaged p.P a.W (F p q) (finiteTable p μ q)
    (fun i => (μ i:ℝ)) ((p.ε/4)^q:ℚ) p.label p.reads (fun y => incidence (p.P.arc y)) unit
    (fun y => unit_sum _)
  unfold CutJoint.read at hx
  erw [hx]
  unfold F VectorBudget.finiteWidth finiteTable Signed.prepared Signed.u
  rw [CutDyadic.height_eq,CutDyadic.resolution_eq,hr'.levels,p.models.left,p.models.right]
  exact CutVector.approximation _ _ Prod.fst ((p.X.build p.ε).error _) (by positivity)
    (fun i => by exact_mod_cast hμ i) hs' hq hr he'.le
    (by simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using
      CutVector.quarter_budget hq (by positivity) (CutParameters.resolution_error he')) hw

end
end IntervalSums.Machine.JointLP.Extra
