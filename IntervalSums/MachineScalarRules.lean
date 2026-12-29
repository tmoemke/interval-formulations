/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalarEdges
public import IntervalSums.MachineOrdReady
public import IntervalSums.MachineScalarRawTime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a raw instance to the complete priced grammar

The tape machine visits each candidate and computes the ordinary
and annotation tests. Each accepted candidate contributes exactly
one record in the order used by the executable dynamic program.
-/
namespace IntervalSums.Machine.ScalarRaw
open TreeDP Protocol
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, Fintype (Z i)]
    {v : (i : ι) → (p i).Choice}

theorem production_pt (he : Evaluates p) (h : PT R x (fun i => (p i).input))
    (hv : PT R x (fun i => Catalog.candidate (p i).sk (p i).ak (v i))) :
    PT R x (fun i => (p i).production (v i)) := by
  have hc := total_pt he h hv
  unfold Catalog.candidate Catalog.base pairKey at hv
  have hs := hv.left.left
  have ho := order_pt h hs
  have hm := message_pt hv.left.right.left
  have hk := children hs hv.right.left hv.right.right.left hv.right.right.right hv.left.right.right
  have hs' := hs.pair hv.right.left
  have hr := root (v := fun i => ((v i).1.1,(v i).2.1)) h (localChecks h) hs'
  exact ho.pair (hs'.pair (hr.pair (hc.pair (hm.pair hk))))

theorem filtered {S A I Z : Type} {n : ℕ} (p : Request S A I Z n)
    [Fintype I] [Nonempty I] [Fintype Z] (v : p.Choice) :
    (if ScalePT.bit (Enumerate.legal p.P p.units (((p.ε/2/8):ℚ):ℝ) p.scalar.W v)
      then Frame.encode (p.production v) [] else []) =
    table p.scalar.system.rule (Enumerate.toTuple p.scalar.judge v).toList := by
  cases ht : Enumerate.toTuple p.scalar.judge v with
  | none =>
    have hv : ¬Enumerate.legal p.P p.units (((p.ε/2/8):ℚ):ℝ) p.scalar.W v := by
      intro hl
      unfold Enumerate.toTuple at ht
      split at ht
      · contradiction
      · rename_i hno; exact hno hl
    rw [if_neg (mt (ScalePT.bit_true _).mp hv)]
    rfl
  | some t =>
    rw [(Enumerate.toTuple_iff p.scalar.judge v t).mp ht]
    have hv : Enumerate.legal p.P p.units (((p.ε/2/8):ℚ):ℝ) p.scalar.W
        (Enumerate.eraseTuple t) := ⟨t.val.1.property,t.property⟩
    rw [if_pos ((ScalePT.bit_true _).mpr hv),p.production_eq]
    rfl

theorem filter_pt (he : Evaluates p) (h : PT R x (fun i => (p i).input))
    (hv : PT R x (fun i => Catalog.candidate (p i).sk (p i).ak (v i))) :
    PT R x (fun i => table (p i).scalar.system.rule
      (Enumerate.toTuple (p i).scalar.judge (v i)).toList) := by
  have ok := legal h (localChecks h) hv
  have recd := production_pt he h hv
  have nil := PT.const h.input []
  exact (ok.ite (recd.pair nil) nil).eq (fun i => filtered (p i) (v i))

theorem build_pt (he : Evaluates p) (h : PT R x (fun i => (p i).input))
    (hd : Bound R (fun i => 2^Enumerate.bits (p i).ε))
    (hm : Bound R (fun i => 2^(2^Enumerate.depth (p i).ε))) :
    PT R x (fun i => (p i).scalar.input) := by
  have hD := fun i => Enumerate.bits_pos (p i).he (p i).h1
  obtain ⟨hs,hc⟩ := Catalog.tables hD (length h) (height h) (digits h) (depth h) hd hm
    (states h) (letters h)
  let l := fun i => (Enumerate.candidates (n i) (p i).cache.height (Enumerate.depth (p i).ε)
    (hD i) (p i).ss (p i).aa).entries
  let ix := fun j : StepIndex l => j.1
  have z := hc.localInput
  have g := filter_pt (v := fun j => record l j) (p := fun j => p (ix j))
    (ScalePT.Evaluates.pull he ix) (z.right.comp (h.pull ix)) z.left
  have ht := hc.filterMapRows (B := fun i => (p i).ProdType)
    (f := fun i => (p i).scalar.system.rule) (fun i => Enumerate.toTuple (p i).scalar.judge) g
  exact (length h).pair ((height h).pair (hs.pair ht))

theorem result_pt (he : Evaluates p) :
    PT (fun i => budget (p i).input (p i).ε) (fun i => (p i).input)
      (fun i => (p i).scalar.result) :=
  scalar_pt (fun i => (p i).scalar) (build_pt he
    (PT.id (bShort (fun i => (p i).input) (fun i => (p i).ε)))
    (bDigits _ _ (fun i => (p i).he)) (bExp _ _))

end IntervalSums.Machine.ScalarRaw
