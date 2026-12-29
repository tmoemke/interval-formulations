/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramRequest
public import IntervalSums.MachineScalarRawGraph
public import IntervalSums.MachineLPCatalog

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scale reduction for the LP on the original input

The turn grammar uses the supplied accuracy. The preparation routine
halves its accuracy parameter, so it is invoked at twice that value.
-/
namespace IntervalSums.Machine.GramLP
open Words.Dimensions

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}

theorem twice (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ratField (2 * (p i).ε)) :=
  (PT.const h.input (ratField 2)).mulRat (ScalarRaw.accuracy h.right.right)

theorem plan (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ScalePT.encode ((p i).d.plan (p i).ε (p i).qs)) := by
  have g := h.right.right
  apply (PT.dataTable (fun i => (p i).d.toData) (fun i => (p i).qs)
    (ScalarRaw.horizon g) (twice h) (ScalarRaw.queries g).namedScales).eq
  intro i
  simp only [Signed.Gram.Input.plan,Enumerate.Data.table,
    show 2 * (p i).ε / 2 = (p i).ε by ring]

theorem planHeight (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks ((p i).d.plan (p i).ε (p i).qs).height) := by
  have t := plan h
  exact tick_add (ScalarRaw.horizon h.right.right).tickClog
    (tick_mul t.scaleEntries.size t.scaleCap.ceilRat.tickClog)

theorem planDigits (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (Scale.digits ((p i).ε : ℝ))) :=
  (twice h).scalarBitTicks.eq (fun _ => congrArg ticks (Signed.Gram.Input.digits_eq _))

theorem levels (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => assoc (p i).key
      (fun v => ticks ((p i).d.level (p i).ε (p i).qs v)) (p i).qs.data) := by
  have q := ScalarRaw.queries h.right.right
  unfold ScalePT.queries assoc at q
  let ix := fun j : StepIndex (fun i => (p i).qs.data) => j.1
  have z := q.localInput
  have t := z.right.comp ((plan h).pull ix)
  exact q.tabulate _ (z.left.left.pair (t.scaleLevelTicks z.left.right))

theorem level {v : (i : ι) → I i}
    (h : PT R x (fun i => (p i).input)) (hv : PT R x (fun i => (p i).key (v i))) :
    PT R x (fun i => ticks ((p i).d.level (p i).ε (p i).qs (v i))) :=
  (levels h).ordAt hv (fun i => (p i).key_inj)

theorem increments (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => OrdPT.increments ((p i).d.units (p i).ε (p i).qs) (p i).ak (p i).aa) := by
  let idx := fun j : StepIndex (fun i => List.finRange (n i)) => j.1
  let sub := fun k : StepIndex (fun j => (p (idx j)).aa.data) => k.1
  have v := ScalarRaw.amounts h.right.right
  unfold ScalarRaw.Request.amounts assoc at v
  have g := v.localInput
  have cache := g.right.comp ((plan h).pull idx)
  have z := g.left.localInput
  have u := (z.right.comp (cache.pull sub)).scaleUnit z.left.right.left
  exact v.tabulate _ (g.left.tabulate _ (z.left.left.pair u))

end IntervalSums.Machine.GramLP
