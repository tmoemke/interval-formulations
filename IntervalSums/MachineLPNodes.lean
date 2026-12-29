/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPTuples

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Numbered grammar vertices and their root indicators -/
namespace IntervalSums.Machine.LPPT
open Enumerate (Input)
open TurnRead (rules)

variable {ι : Type} {R n H D k : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
    {e : (i : ι) → S i → Tape}
    {ss : (i : ι) → Input (S i)}
    {vs : (i : ι) → Input (Decorated.State (n i) (H i) (D i) (S i) (Fin (2^k i)))}

theorem root {v : (i : ι) → Decorated.State (n i) (H i) (D i) (S i) (Fin (2^k i))}
    (he : ∀ i, Function.Injective (e i))
    (h : PT R x (fun i => OrdPT.ends (P i) (e i) (ss i)))
    (hn : PT R x (fun i => field (n i))) (hh : PT R x (fun i => field (H i)))
    (hv : PT R x (fun i => source (e i) (v i))) :
    TestsPT R x (fun i => (Decorated.grammar (P i) (X i) (δ i) (H i) (D i) (rules (k i))).root
      (v i)) := by
  unfold source pairKey at hv
  exact (PT.ordRoot (X := X) (d := fun _ => 0) he h hn hh hv.left).andBit (label hv.right)

variable [∀ i, DecidableEq (Decorated.State (n i) (H i) (D i) (S i) (Fin (2^k i)))]
    [∀ i, DecidablePred (Decorated.grammar (P i) (X i) (δ i) (H i) (D i) (rules (k i))).root]

theorem nodes_pt (he : ∀ i, Function.Injective (e i))
    (h : PT R x (fun i => OrdPT.ends (P i) (e i) (ss i)))
    (hn : PT R x (fun i => field (n i))) (hh : PT R x (fun i => field (H i)))
    (hv : PT R x (fun i => table (source (e i)) (vs i).data)) :
    PT R x (fun i => table ReaderData.node ((vs i).data.map (ReaderData.toNode
      (Decorated.grammar (P i) (X i) (δ i) (H i) (D i) (rules (k i))) (vs i)))) := by
  let l := fun i => (vs i).data
  let ix := fun j : StepIndex l => j.1
  have z := hv.localInput
  have num := (z.right.comp (hv.pull ix)).number z.left (fun j => source_inj (he (ix j)))
  have bit := root (X := fun j => X (ix j)) (δ := fun j => δ (ix j))
    (fun j => he (ix j)) (z.right.comp (h.pull ix))
    (z.right.comp (hn.pull ix)) (z.right.comp (hh.pull ix)) z.left
  apply hv.mapRows (f := fun _ => ReaderData.node)
  apply (num.pair bit).eq
  intro j
  apply congrArg (Frame.encode _)
  apply congrArg (fun b => [b])
  exact decide_eq_decide.mpr Iff.rfl

end IntervalSums.Machine.LPPT
