/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePanel
public import IntervalSums.MachineGramCheck

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Checking all recorded probes at a retained pivot -/
namespace IntervalSums.Machine.Single.Names
open Catalog Comparison Upper.Uniform Anchor.Subdivision.Slice.Rational.Transcript
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R d U n m : ι → ℕ} {x : ι → Machine.Tape}
    {hp : ∀ i, 0 < U i} {s : (i : ι) → Seed (U i) (hp i)}
    {y : (i : ι) → Number (d i)}

theorem reply_pt {v : (i : ι) → Option (Probe (steps (U i)) × Reply)}
    (hU : PT R x (fun i => ticks (U i)))
    (hs : PT R x (fun i => (GramLP.seeds (U i) (hp i)).code (s i)))
    (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (hv : PT R x (fun i => opt (pairKey Probes.probe fin) (v i))) :
    TestsPT R x (fun i => reply (s i) (y i) (v i) = true) :=
  (Probes.agrees_pt hU hs hd hy hv).iffBit (by
    intro i
    rw [Script.agrees_iff,reply_iff]
    exact forall_congr' (fun _ => forall_congr' (fun _ => imp_congr Iff.rfl eq_comm)))

theorem query_pt {e : (i : ι) → Slot (steps (U i)) → Option (Probe (steps (U i)) × Reply)}
    (hU : PT R x (fun i => ticks (U i)))
    (hs : PT R x (fun i => (GramLP.seeds (U i) (hp i)).code (s i)))

    (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (he : PT R x (fun i => Probes.query (e i))) :
    TestsPT R x (fun i => ∀ j, reply (s i) (y i) (e i j) = true) := by
  unfold Probes.query Probes.vector at he
  have r := reply_pt hU hs hd hy he.right
  have l := he.left.everyVec (fun i _ g => ∀ b, reply (s i) (y i) (g b) = true)
    (by
      intro κ ix j w z h
      apply h.everyVec (fun i _ r => reply (s (ix i)) (y (ix i)) r = true)
      intro κ' ix' b w' z' g
      let a := ix ∘ ix'
      have t := z'.comp (z.pull ix')
      exact reply_pt (s := fun k => s (a k)) (y := fun k => y (a k))
        (t.comp (hU.pull a)) (t.comp (hs.pull a)) (t.comp (hd.pull a)) (t.comp (hy.pull a)) g)
  apply (l.andBit r).iffBit
  intro i
  constructor
  · rintro ⟨hl,hr⟩ (⟨a,b⟩|⟨⟩)
    · exact hl a b
    · exact hr
  exact fun h => ⟨fun a b => h (.inl (a,b)),h (.inr ())⟩

theorem replies_pt {e : (i : ι) → Batch.Budget.Entry (n i) (m i) (steps (U i))}
    {j : (i : ι) → Fin (n i)} (hU : PT R x (fun i => ticks (U i)))
    (hs : PT R x (fun i => (GramLP.seeds (U i) (hp i)).code (s i)))

    (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (he : PT R x (fun i => Physical.entries (e i))) (hj : PT R x (fun i => ticks (j i).val)) :
    TestsPT R x (fun i => ∀ l, l.1.1 = j i → reply (s i) (y i) (e i l) = true) := by
  unfold Physical.entries at he
  have t := he.finIndex hj
  have h := t.everyVec (fun i _ w => ∀ b, reply (s i) (y i) (w b) = true)
    (by
      intro κ ix _ _ h g
      exact query_pt (s := fun k => s (ix k)) (y := fun k => y (ix k))
        (h.comp (hU.pull ix)) (h.comp (hs.pull ix)) (h.comp (hd.pull ix))
        (h.comp (hy.pull ix)) g)
  apply h.iffBit
  intro i
  constructor
  · rintro a ⟨⟨j',k⟩,s⟩ he
    dsimp only at he
    subst j'
    exact a k s
  exact fun a k s => a ((_,k),s) rfl

end IntervalSums.Machine.Single.Names
