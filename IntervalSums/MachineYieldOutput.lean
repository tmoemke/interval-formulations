/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldReader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The complete visible score columns for either scalar LP branch -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open TurnRead.Physical.Build.Closed

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option quotPrecheck false
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

def Request.visible {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    (p : Request S A I Z n) (w : Bool) (M : ℕ) (z : Z) : Test p.Tuple :=
  Literal.output p.F z (p.atLevel w z) M p.m

theorem visible (he : Evaluates p) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (hz : PT R x (fun i => (p i).address (z i)))
    (hw : PT R x (fun i => [w i])) (hM : PT R x (fun i => field (M i)))
    (hb : Bound R (fun i => 2^(2^(p i).m))) :
    Single.Ready R x (label) (fun i => (p i).visible (w i) (M i) (z i)) := by
  have hm := depth_pt 17 (inverse h)
  have gen := Yield.generate (ScalarRaw.length (base_pt h)) hm
    (hb.mono (fun _ => Nat.lt_two_pow_self.le))
  unfold Request.visible Literal.output
  apply Ready.total gen (fun i => (Yield.tags (n i) (p i).m).inj)
  intro κ ix y t hy ht
  have h' := hy.comp (h.pull ix)
  have z' := hy.comp (hz.pull ix)
  exact (indicator (p := fun j => p (ix j)) (z := fun j => z (ix j)) (τ := t)
    (fun j => hμ (ix j)) h' z' (hy.comp (hw.pull ix)) (hy.comp (hM.pull ix)) ht
    (hb.pull ix)).times (addressPrice (p := fun j => p (ix j)) (τ := t)
      (z := fun j => z (ix j)) (ScalePT.Evaluates.pull (score := fun i => (p i).d.score) (code := fun i => (p i).code) he ix) h' z' ht)

theorem reported (he : Evaluates p) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hw : PT R x (fun i => [w i])) (hM : PT R x (fun i => field (M i))) :
    Reported R x p (fun i => (p i).visible (w i) (M i)) := by
  have hz := addressTable h
  have hb : Bound R (fun i => 2^(2^(p i).m)) :=
    hu.mono fun _ => Nat.pow_le_pow_left (Nat.le_add_left _ _) _
  refine ⟨_,fun i => (p i).address_inj,hz,Family.intro hz ?_⟩
  intro κ ix y z hy ht
  exact visible (p := fun j => p (ix j)) (z := z) (ScalePT.Evaluates.pull (score := fun i => (p i).d.score) (code := fun i => (p i).code) he ix)
    (fun j => hμ (ix j)) (hy.comp (h.pull ix)) ht (hy.comp (hw.pull ix))
    (hy.comp (hM.pull ix)) (hb.pull ix)

theorem reportedLocal (he : Evaluates p) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε)) :
    Reported R x p (fun i => (p i).localY) := by
  have e : (fun i => (p i).localY) =
      fun i => (p i).visible (p i).weighted (p i).directOrder := by
    funext i z
    rw [Request.localY,score,withData_eq]
    rfl
  rw [e]
  exact reported he hμ h hu (useMass h) (localOrder h).countNat

theorem reportedCoded (he : Evaluates p) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε)) :
    Reported R x p (fun i => (p i).codedY) := by
  have e : (fun i => (p i).codedY) =
      fun i => (p i).visible false (p i).physicalOrder := by
    funext i z
    rw [Request.codedY,score,withData_eq]
    rfl
  rw [e]
  exact reported he hμ h hu (PT.const h.input _) (codedOrder h).countNat

end
end IntervalSums.Machine.GramLP
