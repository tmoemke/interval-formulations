/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsSigned
public import IntervalSums.MachinePathGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Solving the signed instance and identifying the selected path

The graph compiler is applied to the generated layout. A successful
sequence of indices determines an original path and the auxiliary
choices needed for the signed proof. The latter are discarded at
the final projection.
-/
namespace IntervalSums.Machine.Words.Signed
open CutGraph CutLocal CutPaths CutConstruct CutVector Dyadic Path Path.Counter Mixed

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))

theorem graph_pt (he : evaluator p) (h : PT R x (fun i => (p i).input))
    (ht : Bound R (states p)) : PT R x (fun i => (p i).layout.plan.input) :=
  Path.Counter.graph_pt (fun i => (p i).layout) (layout_pt p h)
    (slots p h) (bits p h) (count_le p ht) (rewards p he h ht)

section Result
variable {V₀ G₀ Y₀ C₀ I₀ D₀ A₀ : Type} {n₀ : ℕ} [Fintype C₀] [Fintype I₀] [Fintype D₀]
    (s : Signed V₀ G₀ Y₀ C₀ I₀ D₀ A₀ n₀)

def accurate (z : Y₀) :=
  let w := fun d => (s.Z.w d : ℝ)
  let cost := fun y => ∑ j, (s.Z.orig j (s.P.arc y j) : ℝ)
  let M := s.X.build s.ε
  ∀ y, CutVector.value w (cost y) (M.actual y) - s.ε * mass w ≤ CutVector.value w (cost z) (M.actual z)

def guarantee (out : Tape) :=
  (out = [false] ∧ ¬ Nonempty Y₀) ∨ ∃ z, out = true :: table s.edge (List.ofFn (s.P.arc z)) ∧
    s.accurate z

variable [DecidableEq G₀] [DecidableEq C₀] [DecidableEq I₀]

def selected (out : Tape) (q : Option (Fin (n₀+1) → Edge G₀ C₀ s.u s.B)) : Prop :=
  match q with
  | none => out = [false] ∧ ¬ Nonempty Y₀
  | some t => out = Solve.answer s.layout.names.order t ∧
      ∃ z, (fun j => (t j).1) = s.P.arc z ∧ s.accurate z

variable [DecidableEq V₀] [Nonempty C₀] [Nonempty I₀]

theorem selected_exists {out : Tape} (ho : s.layout.plan.spec out) :
    ∃ q, s.selected out q := by
  have hc := Path.Counter.correct s.Z s.X s.label s.positive s.P s.models s.reads
    s.check s.checks s.layout.names out ho
  rcases hc with h | ⟨z,hz,hbest⟩
  · exact ⟨none,h⟩
  · exact ⟨some (transition (s.X.build s.ε) s.P.arc z),hz,z.1,rfl,hbest⟩

end Result

variable [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (G i)] [∀ i, Nonempty (I i)]

theorem indices (hg : PT R x (fun i => (p i).layout.plan.input)) :
    ∃ out, PT R x out ∧ ∀ i, ∃ q, (p i).selected (out i) q := by
  obtain ⟨out,h,ho⟩ := Compile.solve_pt (a := fun i => (p i).layout.plan) hg
  exact ⟨out,h,fun i => (p i).selected_exists (ho i)⟩

end IntervalSums.Machine.Words.Signed
