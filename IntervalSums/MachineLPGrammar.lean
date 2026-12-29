/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPPlan
public import IntervalSums.MachineLPNodes
public import IntervalSums.MachineLPRules
public import IntervalSums.MachineGramBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the exact turn grammar from the input tape

A matching reduction is used only to identify the enumerations with the
mathematical alphabets. The machine reads the original request and the
memory length. It generates both the legal labels, needed by the readers,
and the numbered vertex and production tables.
-/
namespace IntervalSums.Machine.GramLP
open Signed.Gram.Grammar (Nodes)
open TurnRead (Choice base)
open Enumerate (Input)
open LPPT

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Request
variable {n : ℕ} {S A I Z : Type} [Fintype I] (p : Request S A I Z n)
    (V : Scale.Reduction n (Scale.scales p.P) (p.ε:ℝ)) (k : ℕ)

omit [Fintype I] in
theorem positiveDigits : 0 < Scale.digits (p.ε : ℝ) :=
  Scale.digits_pos (by exact_mod_cast p.he) (by exact_mod_cast p.h1)

noncomputable def vertices : Input (Nodes n V.H (Scale.digits p.ε) k S) :=
  order (Enumerate.Turn.sources n V.H k p.positiveDigits p.ss)

noncomputable def judge : DecidablePred (Enumerate.Turn.legal
    (H := V.H) (D := Scale.digits p.ε) p.P (Ordinary.integerTable p.P V)
    ((p.ε:ℝ)/8) (TurnRead.rules k)) := fun _ => Classical.propDecidable _

noncomputable def choices : Input (Choice p.P V k) :=
  order (Enumerate.Turn.tuples (p.judge V k) p.positiveDigits p.ss p.aa)

end Request

variable {ι : Type} {R n k : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {V : (i : ι) → Scale.Reduction (n i) (Scale.scales (p i).P) ((p i).ε:ℝ)}

theorem exactHeight (h : PT R x (fun i => (p i).input))
    (hm : ∀ i, Scale.Rational.Matches ((p i).d.plan (p i).ε (p i).qs) (V i)) :
    PT R x (fun i => ticks (V i).H) :=
  (planHeight h).eq (fun i => congrArg ticks (hm i).height)

theorem exactIncrements (h : PT R x (fun i => (p i).input))
    (hm : ∀ i, Scale.Rational.Matches ((p i).d.plan (p i).ε (p i).qs) (V i)) :
    PT R x (fun i => OrdPT.increments (Ordinary.integerTable (p i).P (V i)) (p i).ak (p i).aa) :=
  (increments h).eq (fun i => by rw [(p i).d.units_eq _ _ (hm i)])

theorem alphabets (h : PT R x (fun i => (p i).input))
    (hm : ∀ i, Scale.Rational.Matches ((p i).d.plan (p i).ε (p i).qs) (V i))
    (hk : PT R x (fun i => ticks (k i)))
    (hb : Bound R (fun i => 2^Signed.Gram.Input.digits (p i).ε))
    (hc : Bound R (fun i => 2^k i)) :
    PT R x (fun i => table (source (p i).sk) ((p i).vertices (V i) (k i)).data) ∧
    PT R x (fun i => table (tuple (p i).sk (p i).ak) ((p i).choices (V i) (k i)).data) := by
  have g := base_pt h
  have hp := fun i => (p i).positiveDigits
  obtain ⟨hv,ht⟩ := tables hp (ScalarRaw.length g) (exactHeight h hm) (planDigits h) hk
    (hb.mono (fun i => by rw [Signed.Gram.Input.digits_eq])) hc
    (ScalarRaw.states g) (ScalarRaw.letters g)
  have hd := (ScalarRaw.accuracy g).divRat (b := fun _ => 8) (PT.const h.input _)
  exact ⟨hv,tuples_pt (fun i => (p i).sk_inj) (fun i => (p i).ak_inj)
    (ScalarRaw.ordTransitions g) (exactIncrements h hm) hd (fun i => by norm_cast)
    (planDigits h).countNat hk hp (fun i => (p i).judge (V i) (k i)) ht⟩

variable [∀ i, DecidableEq (Nodes (n i) (V i).H (Scale.digits (p i).ε) (k i) (S i))]
    [∀ i, DecidableEq (Choice (p i).P (V i) (k i))]
    [∀ i, DecidablePred (base (p i).P (V i) (k i)).root]

theorem grammar (h : PT R x (fun i => (p i).input))
    (hm : ∀ i, Scale.Rational.Matches ((p i).d.plan (p i).ε (p i).qs) (V i))
    (hk : PT R x (fun i => ticks (k i)))
    (hb : Bound R (fun i => 2^Signed.Gram.Input.digits (p i).ε))
    (hc : Bound R (fun i => 2^k i)) :
    PT R x (fun i => table (tuple (p i).sk (p i).ak) ((p i).choices (V i) (k i)).data) ∧
    PT R x (fun i => table ReaderData.node (((p i).vertices (V i) (k i)).data.map
      (ReaderData.toNode (base (p i).P (V i) (k i)) ((p i).vertices (V i) (k i))))) ∧
    PT R x (fun i => table ReaderData.rule (((p i).choices (V i) (k i)).data.map
      (ReaderData.toRule (base (p i).P (V i) (k i))
        ((p i).choices (V i) (k i)) ((p i).vertices (V i) (k i))))) := by
  obtain ⟨hv,ht⟩ := alphabets h hm hk hb hc
  have g := base_pt h
  exact ⟨ht,nodes_pt (fun i => (p i).sk_inj) (ScalarRaw.ordEnds g)
    (ScalarRaw.horizon g) (exactHeight h hm).countNat hv,
    rules_pt (fun i => (p i).sk_inj) (fun i => (p i).ak_inj) hv ht⟩

end IntervalSums.Machine.GramLP
