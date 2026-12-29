/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicSolve
public import IntervalSums.CutJointSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar optimization on the generated vector graph

The scalar instance reads the actual expanded transitions. Its linear
objective is the rational reward on those transitions, with the original
linear objective included once. The letter returned to the user is the
original arc name. All counter choices disappear at that projection.
-/

namespace IntervalSums.Machine.Joint
open Words CutPaths CutGraph CutLocal CutConstruct CutVector Mixed
noncomputable section

variable {V G Y C I D A S J Z : Type} {n : ℕ}
    [Fintype C] [Fintype I] [Fintype D] [Fintype Z]
    (p : Signed V G Y C I D A n) (W : Instance (n+1) G S J Z)

def objective (v : Z → ℝ) (y : Y) :=
  CutVector.value (fun d => (p.Z.w d:ℝ))
    (W.payoff (fun j e => p.Z.orig j e) v (p.P.arc y)) ((p.X.build p.ε).actual y)

def Guarantee (v : Z → ℝ) (η : ℝ) (out : Tape) :=
  (out = [false] ∧ ¬ Nonempty Y) ∨ ∃ z, out = true :: table p.edge (List.ofFn (p.P.arc z)) ∧
    ∀ y, objective p W v y - (η * mass v + p.ε * mass (fun d => (p.Z.w d:ℝ))) ≤
      objective p W v z

abbrev Letter := Edge G C p.u p.B

def scalar := CutJoint.scalar (p.P.expand p.B) Prod.fst W

variable [DecidableEq I]

def price (j : Fin (n+1)) (e : Letter p) := Rational.reward p.prepared p.candidates j e

def Answer (v : Z → ℝ) (η : ℝ) (out : Tape) :=
  let L := scalar p W
  let c := fun j e => (price p j e:ℝ)
  (out = [false] ∧ ∀ x, ¬ L.Accepted x) ∨
    ∃ x, out = true :: table (fun e => p.edge e.1) (List.ofFn x) ∧ L.Accepted x ∧
      ∀ y, L.Accepted y → L.payoff c v y - η * mass v ≤ L.payoff c v x

variable [Nonempty C] [Nonempty I]

theorem correct {v : Z → ℝ} {η : ℝ} {out : Tape}
    (h : Answer p W v η out) : Guarantee p W v η out := by
  let M := p.X.build p.ε
  let f := fun j a => (p.Z.orig j a : ℝ)
  let w := fun d => (p.Z.w d : ℝ)
  let cost := fun y => ∑ j, f j (p.P.arc y j)
  let T := p.candidates
  have hr := p.Z.represents p.X p.label p.models p.ε
  have hw (i) : 0 ≤ Rational.weight p.prepared i := by
    unfold Rational.weight
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hε := p.positive
  obtain ⟨_,hwit⟩ := witnesses M _ hw (show 0 < p.ε/4 by positivity)
  rw [weight_eq M p.prepared p.label hr] at hwit
  simp only [Rat.cast_div,Rat.cast_ofNat,sum_alpha] at hwit
  have hprice : (fun j e => (price p j e:ℝ)) = Base.reward (B := p.B) M T p.label w f := by
    funext j e
    exact Rational.reward_eq p.prepared M p.label hr T j e
  rcases h with ⟨hout,hfail⟩ | ⟨x,hout,hx,hbest⟩
  · refine Or.inl ⟨hout,?_⟩
    rintro ⟨y⟩
    let z : Expanded Y C n p.B := (y,fun _ _ => ⟨0,by positivity⟩)
    exact hfail _ ((CutJoint.accepted _ _ _ _).mpr (p.P.legal_transition z))
  obtain ⟨z,rfl⟩ := (p.P.legal_iff p.B _).mp ((CutJoint.accepted _ _ _ _).mp hx)
  refine Or.inr ⟨z.1,?_,?_⟩
  · rw [hout,table,table,List.map_ofFn,List.map_ofFn]
    rfl
  · apply CutCompose.signed_path cost (fun y => W.value (p.P.arc y)) M.actual Prod.fst w v
      (M.error T) (by positivity) (CutParameters.resolution_error (by exact_mod_cast hε))
      hwit z
    intro u
    have hh := hbest (transition M p.P.arc u)
      ((CutJoint.accepted _ _ _ _).mpr (p.P.legal_transition u))
    unfold scalar at hh
    erw [hprice,CutJoint.payoff p.P W T p.label p.reads f cost (fun _ => rfl) w v u,
      CutJoint.payoff p.P W T p.label p.reads f cost (fun _ => rfl) w v z] at hh
    exact hh

end
end IntervalSums.Machine.Joint
