/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CanonicalSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying the full source transcript by separate local checks

The verifier for a mark can have its own selected set and its own
transcript. It compares only the slots of that mark. The transcript
must coincide with the source on the selected set and its ancestors.
Checking each mark once then determines the entire source answer.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Adaptive Comparison.Batch Flow.Transcript
noncomputable section

variable {z : ℕ → ℝ} {a D d f U : ℕ} {hU : 0 < U} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)
    {I : Type} [Fintype I] (α r : I → ℝ) (t : Seed U hU) (y : Answers a U)

abbrev ProbeSlot (a U : ℕ) :=
  Budget.Name (perfect a).size (walks (2^a) 0) × Slot (steps U)

def localAsk (K : Finset (Fin (perfect a).size)) (w : Answers a U) :=
  let u := (profile a D d f c).forget (admitPaths a D d f c) (subset_univ K) (W.full hz)
  readout t (full_scale a) (policy α r a D d f c K u) K
    ((card_le_card (subset_univ K)).trans (full_cap a)) w

theorem localAsk_eq (K : Finset (Fin (perfect a).size)) (w : Answers a U)
    (hs : ∀ l ∈ viewSlots (perfect a) (2^a) 0 U K, y l = w l)
    (l : ProbeSlot a U) (hl : l ∈ viewSlots (perfect a) (2^a) 0 U K) :
    W.probes hz α r t y l = W.localAsk hz α r t K w l := by
  let G := profile a D d f c
  let A := admitPaths a D d f c
  let p := policy α r a D d f c univ (W.full hz)
  let q := policy α r a D d f c K (G.forget A (subset_univ K) (W.full hz))
  have hk := (card_le_card (subset_univ K)).trans (full_cap a)
  have he : ∀ j ∈ (perfect a).kept K, p j = q j := fun j hj =>
    congrArg (G.rule (G.charges α r) (fun _ => r))
      (G.name_forget A (subset_univ K) (W.full hz) j hj)
  have heq := congrFun (agree t (full_scale a) hk (full_cap a) (subset_univ K) he y) l
  simp only [record, if_pos hl,Option.some.injEq,Prod.mk.injEq] at heq
  let Q := search q t (full_scale a) K hk
  have hc := Q.closed (closed q t (full_scale a) K K hk)
  exact heq.1.trans (Q.causal_ask _ l y w (fun j hj => hs j (hc l hl j hj)))

/-- A different verification request is allowed at every pivot. Each
only checks its own answers against the physical coordinate. -/
def LocalChecks : Prop :=
  ∀ i : Fin (perfect a).size, ∃ (K : Finset (Fin (perfect a).size)) (w : Answers a U),
    i ∈ (perfect a).kept K ∧
    (∀ l ∈ viewSlots (perfect a) (2^a) 0 U K, y l = w l) ∧
    ∀ l : ProbeSlot a U, l.1.1 = i →
      w l = (W.localAsk hz α r t K w l).elim 0 (truthful t
        ((W.retained hz K i).readRaw c d (z ((perfect a).orderAt 0 i))))

theorem verified_reply (H : W.LocalChecks hz α r t y) : y = W.reply hz α r t := by
  apply (W.reply_iff hz α r t y).mpr
  intro l
  obtain ⟨K,w,hi,hs,hh⟩ := H l.1.1
  have hl : l ∈ viewSlots (perfect a) (2^a) 0 U K := by simp [viewSlots,hi]
  rw [W.localAsk_eq hz α r t y K w hs l hl,hs l hl,hh l rfl,W.read_raw hz hi]

theorem localChecks_iff : W.LocalChecks hz α r t y ↔ y = W.reply hz α r t := by
  refine ⟨W.verified_reply hz α r t y,?_⟩
  intro he i
  have hc := (W.reply_iff hz α r t y).mp he
  let K := ({i} : Finset (Fin (perfect a).size))
  have hi := (perfect a).subset_kept K (mem_singleton_self i)
  refine ⟨K,y,hi,fun _ _ => rfl,?_⟩
  intro l hl
  have hu : l ∈ viewSlots (perfect a) (2^a) 0 U K := by simp [viewSlots,hl,hi]
  rw [← W.localAsk_eq hz α r t y K y (fun _ _ => rfl) l hu,W.read_raw hz hi]
  exact (hc l).trans (by rw [hl])

end
end IntervalSums.Anchor.Subdivision.Witness
