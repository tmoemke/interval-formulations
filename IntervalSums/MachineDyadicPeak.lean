/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicMax

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Largest available increment at every position

The machine scans exactly the base-graph data used by the expanded
graph compiler. It ignores the dummy transition and sets the contribution
of each unavailable arc to zero before taking the maximum over arcs.
-/

namespace IntervalSums.Machine.Dyadic
open Finset Path.Counter Words.Lists Words.Dimensions Words.Threshold

def peak {V G C : Type} [Fintype G] [Fintype C] {N B n : Nat}
    (a : Layout V G C N B n) (j : Fin n) :=
  univ.sup fun g => if a.check j.succ g then univ.sup (a.inc j g) else 0

def stepTable {n : Nat} (w : Fin n → Nat) :=
  assoc (fun j => field j.val) (fun j => field (w j)) (List.finRange n)

variable {ι : Type} {R n N B : ι → Nat} {x : ι → Tape}
    {C G V : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    (a : (i : ι) → Layout (V i) (G i) (C i) (N i) (B i) (n i))

theorem peakPT (h : PT R x (fun i => (a i).checks)) {j : (i : ι) → Fin (n i)}
    (hj : PT R x (fun i => ticks (j i).val)) :
    PT R x (fun i => field (peak (a i) (j i))) := by
  unfold Layout.checks at h
  have t := tick_add hj (b := fun _ => 1) (PT.const hj.input _)
  have row := h.nth (v := fun i => (j i).succ) t (by
    intro i
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (j i).succ.isLt),
      List.getElem_finRange]
    rfl)
  unfold assoc at row
  have z := row.localInput.left.right
  have c := z.right
  unfold increments at c
  have w := c.supNat (fun j => (a j.1).cs.complete)
  let f := fun i g => if (a i).check (j i).succ g then univ.sup ((a i).inc (j i) g) else 0
  have u := row.tabulate (fun i g => field (f i g)) ((z.left.ite w
    (PT.const z.input (field 0))).eq (by
      intro k
      simp only [f,incAt,Fin.cases_succ]
      split <;> rfl))
  exact u.supNat (fun i => (a i).gs.complete)

theorem peaksPT (h : PT R x (fun i => (a i).checks)) :
    PT R x (fun i => stepTable (peak (a i))) := by
  have d := h
  unfold Layout.checks at d
  have t := (tick_sub d.size (b := fun _ => 1) (PT.const d.input _)).eq
    (z := fun i => ticks (n i)) (fun i => by simp)
  have steps := range_fin_pt ticks (range_pt t)
  let idx := fun j : StepIndex (fun i => List.finRange (n i)) => j.1
  have z := steps.localInput
  have w := peakPT (fun j => a (idx j)) (z.right.comp (h.pull idx))
    (j := record (fun i => List.finRange (n i))) z.left
  exact steps.tabulate _ (z.left.countNat.pair w)

end IntervalSums.Machine.Dyadic
