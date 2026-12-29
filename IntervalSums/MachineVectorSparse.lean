/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The rational network representation of the vector LP

The coefficient of a flow variable in a balance equation is given by
its two endpoint names. Its original arc is the first component of
its name. The start and final conditions are folded into availability.
A positive budget gives one extra inequality. A zero budget forbids
all transitions with nonzero charge, using equations alone.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal CutPaths Dyadic Words Path.Counter Layered

structure Sparse (V G C D : Type) (u B n : ℕ) where
  graph : Layout V G C u B n
  ds : Enumerate.Input D
  score : D → Fin (n+1) → Edge G C u B → ℚ
  bound : ℚ

namespace Sparse

variable {V G C D : Type} {u B n : ℕ} [Fintype C] [DecidableEq C]
    (s : Sparse V G C D u B n)

def encode :=
  Frame.encode (ratField s.bound) (Frame.encode s.graph.plan.input
    (table (fun d => ({s.graph with reward := s.score d}).plan.input) s.ds.data))

def net : Layered (V × State C u B) (Edge G C u B) n where
  src := s.graph.plan.src
  dst := s.graph.plan.dst
  start _ := True
  final _ := True
  allowed j e := s.graph.plan.allow j e = true ∧ (s.bound = 0 → s.graph.reward j e = 0)

noncomputable section
variable [Fintype G] {E : Type} [AddCommGroup E] [Module ℝ E]

def out (orig : Fin (n+1) → G → E) :
    Marginal (Edge G C u B) n →ₗ[ℝ] E × (D → ℝ) × ℝ :=
  linearRead fun j e => (orig j e.1,fun d => (s.score d j e : ℝ),
    if s.bound = 0 then 0 else (s.graph.reward j e : ℝ))

def projection [DecidableEq V] (orig : Fin (n+1) → G → E) : Set (E × (D → ℝ)) :=
  if s.bound = 0 then CutGraph.free s.net (s.out orig)
  else CutGraph.project s.net (s.out orig) s.bound

end
end Sparse

theorem flow_iff {V G : Type} [Fintype G] [DecidableEq V] {n : ℕ}
    (F H : Layered V G n)
    (hs : F.src = H.src) (hd : F.dst = H.dst)
    (ha : ∀ j e, F.Usable j e ↔ H.Usable j e) (z : Marginal G n) :
    F.UnitFlow z ↔ H.UnitFlow z := by
  constructor
  · intro h
    exact ⟨h.nonneg,h.total,fun j e a => h.support j e (mt (ha j e).mp a),
      by rw [← hs,← hd]; exact h.balance⟩
  · intro h
    exact ⟨h.nonneg,h.total,fun j e a => h.support j e (mt (ha j e).mpr a),
      by rw [hs,hd]; exact h.balance⟩

variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n) (B : ℕ)
    (T : Tables C I) [Fintype I] [Fintype C]

def program (μ : I → ℚ) (δ : ℚ) : Sparse V G C D p.u B n :=
  ⟨network p B (penalty p T μ),p.ds,estimate p T,δ⟩

variable [DecidableEq C]

theorem encode_program (μ : I → ℚ) (δ : ℚ) :
    (program p B T μ δ).encode = tape p B T μ δ := rfl

omit [DecidableEq C] [Fintype I] in
theorem tests_eq (j : Fin (n+1)) (e : Edge G C p.u B) (q : I) :
    Rational.tests p.prepared T j.val e.2.1 e.2.2 q =
      failuresAt (p.X.build p.ε) T j.val e.2.1 e.2.2 q := by
  have hr := p.Z.represents p.X p.label p.models p.ε
  unfold Signed.prepared Signed.u
  simp only [Rational.tests, failuresAt, hr.left,hr.right,hr.levels,hr.res]

omit [DecidableEq C] in
theorem penalty_eq (μ : I → ℚ) (j : Fin (n+1)) (e : Edge G C p.u B) :
    (penalty p T μ j e : ℝ) =
      price (p.X.build p.ε) T (fun q => μ q) j.val e.2.1 e.2.2 := by
  simp only [penalty, Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,price,tests_eq p B T]

omit [DecidableEq C] in
theorem zero_iff (j : Fin (n+1)) (e : Edge G C p.u B) :
    penalty p T (fun _ => 1) j e = 0 ↔
      ∀ q, failuresAt (p.X.build p.ε) T j.val e.2.1 e.2.2 q = 0 := by
  simp only [penalty,one_mul,tests_eq p B T,← Nat.cast_sum,Nat.cast_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

theorem usable (μ : I → ℚ) (δ : ℚ) (j : Fin (n+1)) (e : Edge G C p.u B) :
    (program p B T μ δ).net.Usable j e ↔
      (p.P.expand B).Usable j e ∧ (δ = 0 → penalty p T μ j e = 0) := by
  change ((p.P.checkExpansion B p.check j e = true ∧ (δ = 0 → penalty p T μ j e = 0)) ∧
    (j = 0 → True) ∧ (j = Fin.last n → True)) ↔ _
  rw [p.P.checkExpansion_spec B p.checks]
  simp [Usable]

variable [Fintype G] {E : Type} [AddCommGroup E] [Module ℝ E]
    (orig : Fin (n+1) → G → E)

theorem read (μ : I → ℚ) (δ : ℚ) :
    (program p B T μ δ).out orig =
      readout (B := B) (p.X.build p.ε) T (if δ = 0 then 0 else fun i => (μ i : ℝ)) p.label orig := by
  have hr := p.Z.represents p.X p.label p.models p.ε
  unfold Sparse.out CutLocal.readout
  congr 1
  funext j e
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext d
    exact Rational.estimate_eq _ _ _ hr T j.val e.1 e.2.2 d
  · change (if δ = 0 then 0 else (penalty p T μ j e : ℝ)) = price _ _ _ _ _ _
    split
    · simp [price]
    · exact penalty_eq p B T μ j e

variable [DecidableEq V]

theorem averaged (μ : I → ℚ) (δ : ℚ) (hδ : 0 < δ) :
    (program p B T μ δ).projection orig =
      CutGraph.project (p.P.expand B) (readout (B := B) (p.X.build p.ε) T (fun q => μ q) p.label orig) δ := by
  have he := flow_iff (program p B T μ δ).net (p.P.expand B) rfl rfl
    (by intro j e; simp only [usable,hδ.ne',false_implies,and_true])
  unfold Sparse.projection
  rw [read,if_neg hδ.ne']
  change (if δ = 0 then _ else CutGraph.project _ _ (δ:ℝ)) = _
  rw [if_neg hδ.ne']
  simp only [CutGraph.project,he]
  rfl

theorem uniform (o : Fin (n+1) → G → E) :
    (program p B T (fun _ => 1) 0).projection o =
      CutGraph.free (p.P.passing B T) (readout (B := B) (p.X.build p.ε) T 0 p.label o) := by
  have he := flow_iff (program p B T (fun _ => 1) 0).net (p.P.passing B T) rfl rfl (by
    intro j e
    rw [usable]
    simp only [zero_iff, Usable,Base.passing,true_implies]
    tauto)
  unfold Sparse.projection
  rw [read,if_pos rfl,if_pos (show (program p B T (fun _ => 1) 0).bound = 0 from rfl)]
  simp only [CutGraph.free,he]
  rfl

end IntervalSums.Machine.VectorLP
