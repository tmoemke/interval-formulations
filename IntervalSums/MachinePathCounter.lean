/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathTime
public import IntervalSums.CutConstruct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Applying the tape solver to the signed counter graph

The generated lists of CutConstruct determine the local rewards.
This establishes the signed guarantee for the output of the machine
on that graph, including the empty language. The graph interface
separates this proof from the cost of constructing the local rewards.
-/
namespace IntervalSums.Machine.Path.Counter
open CutPaths CutGraph CutLocal CutVector Mixed CutConstruct

variable {V G Y C I D A : Type} {n h l B : ℕ}
    [Fintype C] [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq C] [DecidableEq G]
    (M : CutFormulation.Instance Y C I D A n h l)
    (R : Rational.Input G C I D n)

def Guarantee (P : Base M V G) (ε : ℚ) (o : Enumerate.Input (Edge G C (M.g n) B))
    (out : Tape) :=
  let w := fun d => (R.w d : ℝ)
  let cost := fun y => ∑ j, (R.orig j (P.arc y j) : ℝ)
  (out = [false] ∧ ¬ Nonempty Y) ∨ ∃ x : Expanded Y C n B,
    out = Solve.answer o (transition M P.arc x) ∧
    ∀ y, CutVector.value w (cost y) (M.actual y) - ε * mass w ≤
      CutVector.value w (cost x.1) (M.actual x.1)

variable [DecidableEq V] [Nonempty C] [Nonempty I]

def lists (ε : ℚ) :=
  generate M.g n h l M.a M.b M.lev (Rational.weight R) (ε/4)

def rank (C I : Type) [Fintype C] [Fintype I] (h l : ℕ) (ε : ℚ) :=
  width (Fintype.card I) (Fintype.card C) h l (ε/4)

omit [DecidableEq C] [DecidableEq V] in
theorem signed {ε : ℚ} (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ (ε : ℝ) / 4)
    (P : Base M V G) (label : D → G → A) (hr : Rational.Represents R M label)
    (ha : ReadsArc M P.arc label)
    (check : Fin (n+1) → G → Bool) (hc : P.graph.Checks check)
    (o : Enumerate.Input (Edge G C (M.g n) (rank C I h l ε))) (out : Tape)
    (hs : Solve.outputSpec (P.expand (rank C I h l ε)).src (P.expand (rank C I h l ε)).dst o
      (P.checkExpansion _ check) (Rational.reward R (lists M R ε)) out) :
    Guarantee M R P ε o out := by
  classical
  let B := rank C I h l ε
  let T := lists M R ε
  let F := P.expand B
  let w := fun d => (R.w d : ℝ)
  let cost := fun y => ∑ j, (R.orig j (P.arc y j) : ℝ)
  have he : P.checkExpansion B check = F.permit := by
    funext j e
    exact Bool.eq_iff_iff.mpr ((P.checkExpansion_spec B hc j e).trans
      (by rw [Layered.permit, decide_eq_true_iff]))
  unfold Solve.outputSpec at hs
  rw [he] at hs
  rcases hs with ⟨hout,hfail⟩ | ⟨p,hout,hp,hbest⟩
  · refine Or.inl ⟨hout,?_⟩
    rintro ⟨y⟩
    let x : Expanded Y C n B := (y,fun _ _ => ⟨0,by positivity⟩)
    exact hfail _ ((F.valid_iff _).mpr (P.legal_transition x))
  · obtain ⟨x,rfl⟩ := (P.legal_iff B p).mp ((F.valid_iff _).mp hp)
    refine Or.inr ⟨x,hout,?_⟩
    have hn (i) : 0 ≤ Rational.weight R i := by
      unfold Rational.weight
      exact Finset.sum_nonneg fun _ _ => by split <;> positivity
    obtain ⟨_,hw⟩ := witnesses M _ hn (show 0 < ε/4 by positivity)
    rw [weight_eq M R label hr] at hw
    simp only [Rat.cast_div,Rat.cast_ofNat,sum_alpha] at hw
    apply penalized_best cost M.actual Prod.fst w (M.error T) (by positivity) hl hw x
    intro z
    have hh := Rat.cast_le (K := ℝ) |>.mpr
      (hbest _ ((F.valid_iff _).mpr (P.legal_transition z)))
    simp only [Rat.cast_sum,Rational.reward_eq R M label hr] at hh
    let f := fun j g => (R.orig j g : ℝ)
    change M.penalized T cost w z ≤ M.penalized T cost w x
    rw [P.reward_sum T label ha w cost f (fun _ => rfl) z,
      P.reward_sum T label ha w cost f (fun _ => rfl) x]
    exact hh

/-- The order and names are parameters of the expanded graph encoding.
No choice of these data affects the additive guarantee. -/
structure Names (V G C : Type) (N B : Nat) where
  node : V × State C N B → Tape
  edge : Edge G C N B → Tape
  node_inj : Function.Injective node
  edge_inj : Function.Injective edge
  order : Enumerate.Input (Edge G C N B)

def plan (ε : ℚ) (P : Base M V G) (check : Fin (n+1) → G → Bool)
    (names : Names V G C (M.g n) (rank C I h l ε)) :
    Compile.Plan (V × State C (M.g n) (rank C I h l ε)) (Edge G C (M.g n) (rank C I h l ε)) n :=
  ⟨(P.expand _).src,(P.expand _).dst,names.node,names.edge,names.node_inj,names.edge_inj,
    names.order,P.checkExpansion _ check,Rational.reward R (lists M R ε)⟩

omit [DecidableEq C] in
theorem correct (Z : Problem G C I D n) (X : CutParameters.Data Y C I D A n)
    (label : D → G → A) {ε : ℚ} (hε : 0 < ε)
    (P : Base (X.build ε) V G) (hz : Z.Models X label) (ha : ReadsArc (X.build ε) P.arc label)
    (check : Fin (n+1) → G → Bool) (hc : P.graph.Checks check)
    (names : Names V G C (X.g n)
      (rank C I (CutParameters.height (X.g n)) (CutParameters.resolution ε) ε))
    (out : Tape)
    (hs : (plan (X.build ε) (Z.prepare (X.g n) ε) ε P check names).spec out) :
    Guarantee (X.build ε) (Z.prepare (X.g n) ε) P ε names.order out :=
  signed (X.build ε) (Z.prepare (X.g n) ε) hε
    (CutParameters.resolution_error (by exact_mod_cast hε))
    P label (Z.represents X label hz ε) ha check hc names.order out hs

end IntervalSums.Machine.Path.Counter
