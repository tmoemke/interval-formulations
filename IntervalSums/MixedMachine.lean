/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedForm
public import IntervalSums.AdaptiveCapEntryPT
public import IntervalSums.ServiceDPTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing the mixed LP and optimizing from the graph of reports
The controller constructs the original pivot grammar and all its scan
transitions before the capacity expansion. It uses no list of admissible
decisions or reachable states as input.
-/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine CutPaths Adaptive Adaptive.Cap CutCommonWord
noncomputable section

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}
    {t : (i : ι) → Act (D i).X (D i).B} {q : ι → ℕ}

theorem payload_pt (solve : Bool) (h : PT R x (fun i => (D i).input))
    (a : PT R x (fun i => (D i).raw (t i))) :
    PT R x (fun i => (D i).payload solve (t i)) :=
  by_act h a (fun i => (D i).payload solve)
    (fun _ _ _ l g e => start_payload solve l g e)
    (fun _ _ _ _ l g k y u => scan_payload solve l g k y u)
    (fun _ _ l g => finish_payload solve l g)

theorem book_pt (solve : Bool) (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => ((D i).book solve).input) := by
  let l := fun i => (D i).rules.data
  let ix := fun j : StepIndex l => j.1
  have a := rules_pt h
  have z := a.localInput
  have m := z.right.comp (h.pull ix)
  have f := entry_pt (t := record l) solve m z.left (payload_pt solve m z.left)
  have cols := a.tabulate (fun i => (D i).entry solve) f
  have root := ((PT.const h.input [false]).pair (root_pt h)).pair (PT.const h.input [])
  exact h.left.pair ((states_pt h).pair (root.pair cols))

theorem input_size (h : PT R x (fun i => (D i).input)) :
    Bound R (fun i => (D i).n + (D i).n + Fintype.card (D i).I) := by
  have ht : PT R x (fun i => table (D i).data.ask (ordered (D i).I)) := h.right.right.right.left
  have hn := h.right.left.count_bound
  exact (hn.add hn).add (ht.size.count_bound.mono (by intro i; simp [ordered]))

theorem form_pt {H : (i : ι) → (D i).Graph (q i)} {b : ι → ℚ}
    (h : PT R x (fun i => (D i).input))
    (p : Bound R (fun i => 2^bits (D i).P))
    (g : PT R x (fun i => (H i).input (D i).key))
    (hb : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => (D i).form (q i) (H i) (b i)) :=
  hb.pair (Book.product_pt (B := fun i => (D i).book false)
    (D := H) 3 (book_pt false h) p g (fun _ t => short_arity _ _ _ _ t))

theorem solve_pt {H : (i : ι) → (D i).Graph 1}
    (h : PT R x (fun i => (D i).input))
    (p : Bound R (fun i => 2^bits (D i).P))
    (g : PT R x (fun i => (H i).input (D i).key)) :
    PT R x (fun i => ((D i).task (H i)).output) :=
  ServiceDP.Task.raw_pt (F := fun i => (D i).task (H i))
    ((book_pt true h).pair g) p (input_size h)

end
end IntervalSums.MixedPivot.Case
