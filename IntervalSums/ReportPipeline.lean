/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportGuarantee

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The assembled controllers from the original rational data
The input carries the norm only when a formulation is requested. Neither
input includes a table of reports, a recursion, or a proposed solution.
-/
namespace IntervalSums.ReportRaw
open MixedService Machine Adaptive.Cap Signed.Gram.Parameters
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

namespace Raw
variable {V G I : Type} {n : ℕ} [Fintype I] (p : Raw V G I n)
def lpInput (c : ℕ) (r : Power) :=
  Frame.encode (ratField (GramLP.exponent r)) (p.sourceTape c)

def resource (t : Tape) {c : ℕ} (hc : 0 < c) (q : ℕ) :=
  t.length + 2^p.bits q + 2^Adaptive.Cap.bits (p.config c hc)

end Raw

variable {ι : Type} {R n c q : ι → ℕ} {x : ι → Tape}
    {V G I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {p : (i : ι) → Raw (V i) (G i) (I i) (n i)}
    (hc : ∀ i, 0 < c i)
    (ev : Evaluator p)

include ev in
theorem form_pt (r : ι → Power) (h : PT R x (fun i => (p i).lpInput (c i) (r i)))
    (hb : Bound R (fun i => 2^(p i).bits ((p i).selectedQ (r i).real)))
    (ha : Bound R (fun i => 2^Adaptive.Cap.bits ((p i).config (c i) (hc i)))) :
    PT R x (fun i => (p i).printed (r i).real (hc i)) := by
  let k := fun i => (p i).selectedQ (r i).real
  let D := fun i => (p i).instanceOf (k i) (c i) (hc i)
  have ht := Raw.powerQ_pt (a := p) r h.right.left h.left
  exact MixedPivot.Case.form_pt (D := D) (q := k)
    (H := fun i => (p i).reportGraph (k i)) (b := fun i => (p i).budget (k i))
    (case_pt hc ev h.right ht hb) ha (graph_pt h.right.left ht hb) (budget_pt h.right.left ht)

include ev in
theorem objective_pt (h : PT R x (fun i => (p i).sourceTape (c i)))
    (hb : Bound R (fun i => 2^(p i).bits 1))
    (ha : Bound R (fun i => 2^Adaptive.Cap.bits ((p i).config (c i) (hc i)))) :
    PT R x (fun i => ((p i).task (hc i)).input) := by
  let D := fun i => (p i).instanceOf 1 (c i) (hc i)
  have t := PT.const h.input (ticks 1)
  exact Book.product_pt (B := fun i => (D i).book true)
    (D := fun i => (p i).reportGraph 1) 3
    (MixedPivot.Case.book_pt (D := D) true (case_pt hc ev h t hb))
    ha (graph_pt h.left t hb) (fun _ s => MixedPivot.short_arity _ _ _ _ s)

include ev in
theorem solution_pt (h : PT R x (fun i => (p i).sourceTape (c i)))
    (hb : Bound R (fun i => 2^(p i).bits 1))
    (ha : Bound R (fun i => 2^Adaptive.Cap.bits ((p i).config (c i) (hc i)))) :
    PT R x (fun i => ((p i).task (hc i)).output) := by
  let D := fun i => (p i).instanceOf 1 (c i) (hc i)
  have t := PT.const h.input (ticks 1)
  exact MixedPivot.Case.solve_pt (D := D) (H := fun i => (p i).reportGraph 1)
    (case_pt hc ev h t hb) ha (graph_pt h.left t hb)

include ev in
theorem lpController (r : ι → Power) :
    let a := fun i => (p i).lpInput (c i) (r i)
    PT (fun i => (p i).resource (a i) (hc i) ((p i).selectedQ (r i).real)) a
      (fun i => (p i).printed (r i).real (hc i)) := by
  intro a
  apply form_pt hc ev r
  · exact PT.id ((Bound.base _).mono (by intro i; unfold Raw.resource; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  · exact (Bound.base _).mono (by intro i; unfold Raw.resource; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · exact (Bound.base _).mono (by intro i; unfold Raw.resource; exact Nat.le_add_left _ _)

include ev in
theorem scalarController :
    let a := fun i => (p i).sourceTape (c i)
    let R := fun i => (p i).resource (a i) (hc i) 1
    PT R a (fun i => ((p i).task (hc i)).input) ∧
    PT R a (fun i => ((p i).task (hc i)).output) := by
  intro a r
  have h : PT r a a := PT.id ((Bound.base r).mono (by intro i; unfold r Raw.resource; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have b : Bound r (fun i => 2^(p i).bits 1) :=
    (Bound.base r).mono (by intro i; unfold r Raw.resource; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have d : Bound r (fun i => 2^Adaptive.Cap.bits ((p i).config (c i) (hc i))) :=
    (Bound.base r).mono (by intro i; unfold r Raw.resource; exact Nat.le_add_left _ _)
  exact ⟨objective_pt hc ev h b d,solution_pt hc ev h b d⟩

end
end IntervalSums.ReportRaw
