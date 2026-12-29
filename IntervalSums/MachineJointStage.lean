/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a priced edge list to a scalar transition and price table

The transition predicate uses the availability test on the edge
and compares its two endpoint names with the two scalar states.
-/

namespace IntervalSums.Machine.Joint
open Path.Compile
open Enumerate (Input)

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}
    {V G : ι → Type} {b : (i : ι) → Stage (V i) (G i)}
    {l : (i : ι) → List (V i)} {s t : (i : ι) → V i} {e : (i : ι) → G i}
    {f : (i : ι) → V i → G i → V i → Prop}

theorem test (h : PT R x (fun i => (b i).entry (e i)))
    (hs : PT R x (fun i => (b i).node (s i))) (ht : PT R x (fun i => (b i).node (t i)))
    (hf : ∀ i, ((b i).allow (e i) = true ∧ (b i).src (e i) = s i ∧ (b i).dst (e i) = t i) ↔
      f i (s i) (e i) (t i)) :
    TestsPT R x (fun i => f i (s i) (e i) (t i)) := by
  unfold Stage.entry at h
  have ha : TestsPT R x (fun i => (b i).allow (e i) = true) := by
    apply h.right.right.right.left.eq
    intro i
    cases hh : (b i).allow (e i) <;> simp [hh]
  have hc : TestsPT R x (fun i => (b i).src (e i) = s i) := by
    apply (h.right.left.same hs).eq
    intro i
    simp only [List.cons.injEq, and_true]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,(b i).node_inj.eq_iff,ScalePT.bit_true]
  have hd : TestsPT R x (fun i => (b i).dst (e i) = t i) := by
    apply (h.right.right.left.same ht).eq
    intro i
    simp only [List.cons.injEq, and_true]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,(b i).node_inj.eq_iff,ScalePT.bit_true]
  exact (ha.andBit (hc.andBit hd)).iffBit hf

theorem targets (h : PT R x (fun i => (b i).entry (e i)))
    (hs : PT R x (fun i => (b i).node (s i)))
    (hv : PT R x (fun i => table (b i).node (l i)))
    (hf : ∀ i t, ((b i).allow (e i) = true ∧ (b i).src (e i) = s i ∧ (b i).dst (e i) = t) ↔
      f i (s i) (e i) t) :
    PT R x (fun i => assoc (b i).node
      (fun t => [ScalePT.bit (f i (s i) (e i) t)]) (l i)) := by
  let ix := fun z : StepIndex l => z.1
  have z := hv.localInput
  have check := test (b := fun j => b (ix j)) (s := fun j => s (ix j))
    (e := fun j => e (ix j)) (t := record l) (f := fun j => f (ix j))
    (z.right.comp (h.pull ix)) (z.right.comp (hs.pull ix)) z.left (fun j => hf (ix j) _)
  exact hv.tabulate _ (z.left.pair check)

theorem moves (h : PT R x (fun i => (b i).input))
    (hs : PT R x (fun i => (b i).node (s i)))
    (hv : PT R x (fun i => table (b i).node (l i)))
    (hf : ∀ i e t, ((b i).allow e = true ∧ (b i).src e = s i ∧ (b i).dst e = t) ↔
      f i (s i) e t) :
    PT R x (fun i => assoc (b i).edge (fun e => assoc (b i).node
      (fun t => [ScalePT.bit (f i (s i) e t)]) (l i)) (b i).order.data) := by
  let ls := fun i => (b i).order.data
  let ix := fun z : StepIndex ls => z.1
  unfold Stage.input at h
  have z := h.localInput
  have body := targets (b := fun j => b (ix j)) (s := fun j => s (ix j))
    (e := record ls) (l := fun j => l (ix j)) (f := fun j => f (ix j)) z.left
    (z.right.comp (hs.pull ix)) (z.right.comp (hv.pull ix)) (fun j => hf (ix j) _)
  exact h.tabulate _ (z.left.left.pair body)

theorem layer (h : PT R x (fun i => (b i).input))
    (hv : PT R x (fun i => table (b i).node (l i)))
    (hf : ∀ i s e t, ((b i).allow e = true ∧ (b i).src e = s ∧ (b i).dst e = t) ↔ f i s e t) :
    PT R x (fun i => assoc (b i).node (fun s => assoc (b i).edge (fun e =>
      assoc (b i).node (fun t => [ScalePT.bit (f i s e t)]) (l i)) (b i).order.data) (l i)) := by
  let ix := fun z : StepIndex l => z.1
  have z := hv.localInput
  have body := moves (b := fun j => b (ix j)) (s := record l)
    (l := fun j => l (ix j)) (f := fun j => f (ix j))
    (z.right.comp (h.pull ix)) z.left (z.right.comp (hv.pull ix)) (fun j => hf (ix j) _)
  exact hv.tabulate _ (z.left.pair body)

theorem amounts {A : ι → Type} {aa : (i : ι) → Input (A i)}
    {key : (i : ι) → A i → Tape} {text : (i : ι) → G i → Tape}
    {w : (i : ι) → A i → Rat} {project : (i : ι) → G i → A i}
    (h : PT R x (fun i => (b i).input))
    (ht : PT R x (fun i => assoc (key i) (fun a => ratField (w i a)) (aa i).data))
    (hk : ∀ i, Function.Injective (key i))
    (he : ∀ i e, (b i).edge e = Frame.encode (key i (project i e)) (text i e)) :
    PT R x (fun i => assoc (b i).edge
      (fun e => Frame.encode (ratField (w i (project i e))) (ratField ((b i).reward e)))
      (b i).order.data) := by
  let ls := fun i => (b i).order.data
  let ix := fun z : StepIndex ls => z.1
  unfold Stage.input at h
  have z := h.localInput
  have letter := z.left.left
  have base := (letter.eq (fun j => he (ix j) _)).left
  have fee := (z.right.comp (ht.pull ix)).lookup base
    (fun j a => @hk (ix j) a _) (fun j => (aa (ix j)).nodup)
    (fun j => (aa (ix j)).complete _)
  exact h.tabulate _ (letter.pair (fee.pair z.left.right.right.right.right))

end IntervalSums.Machine.Joint
