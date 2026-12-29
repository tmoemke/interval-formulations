/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramTruth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Checking every slot of an endpoint transcript -/
namespace IntervalSums.Machine

theorem PT.everyVec {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {A : (i : ι) → Fin (n i) → Type}
    {e : (i : ι) → ∀ j, A i j → Tape} {v : (i : ι) → ∀ j, A i j}
    (h : PT R x (fun i => Catalog.vec (e i) (v i)))
    (f : (i : ι) → (j : Fin (n i)) → A i j → Prop)
    (body : ∀ {κ : Type} (ix : κ → ι) (j : (k : κ) → Fin (n (ix k))) (y : κ → Tape),
      PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun k => e (ix k) (j k) (v (ix k) (j k))) →
      TestsPT (R ∘ ix) y (fun k => f (ix k) (j k) (v (ix k) (j k)))) :
    TestsPT R x (fun i => ∀ j, f i j (v i j)) := by
  unfold Catalog.vec at h
  let ix := fun j : Catalog.Axis n => j.1
  have g := h.everyRows (fun i j => f i j (v i j))
    (body ix (Catalog.atAxis n) _ h.localInput.right h.localInput.left)
  exact g.iffBit (by simp)

namespace Probes
open Catalog Comparison Upper.Uniform
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R d U r n m : ι → ℕ} {x : ι → Machine.Tape}
    {hp : ∀ i, 0 < U i} {s : (i : ι) → Seed (U i) (hp i)}
    {y : (i : ι) → Number (d i)}

theorem request_pt {e : (i : ι) → Upper.Uniform.Request (U i)}
    (hU : PT R x (fun i => ticks (U i)))
    (hs : PT R x (fun i => (GramLP.seeds (U i) (hp i)).code (s i)))
    (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (he : PT R x (fun i => request (e i))) :
    TestsPT R x (fun i => ∀ j, Script.agrees (truthful (s i) (y i)) ((e i).val j) = true) := by
  unfold request query vector at he
  have r := agrees_pt hU hs hd hy he.right
  have l := he.left.everyVec (fun i _ g => ∀ b, Script.agrees (truthful (s i) (y i)) (g b) = true)
    (by
      intro κ ix j w z h
      apply h.everyVec (fun i _ r => Script.agrees (truthful (s (ix i)) (y (ix i))) r = true)
      intro κ' ix' b w' z' g
      let a := ix ∘ ix'
      have t := z'.comp (z.pull ix')
      exact agrees_pt (s := fun k => s (a k)) (y := fun k => y (a k))
        (t.comp (hU.pull a)) (t.comp (hs.pull a)) (t.comp (hd.pull a)) (t.comp (hy.pull a)) g)
  apply (l.andBit r).iffBit
  intro i
  constructor
  · rintro ⟨hl,hr⟩ (⟨a,b⟩|⟨⟩)
    · exact hl a b
    · exact hr
  exact fun h => ⟨fun a b => h (.inl (a,b)),h (.inr ())⟩

theorem check_number {e : (i : ι) → Script (U i) (r i)}
    (hU : PT R x (fun i => ticks (U i)))
    (hs : PT R x (fun i => (GramLP.seeds (U i) (hp i)).code (s i)))
    (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (he : PT R x (fun i => script (e i))) :
    PT R x (fun i => [Script.check (s i) (e i) (y i)]) := by
  unfold script at he
  have t := he.everyVec (fun i _ a => ∀ j, Script.agrees (truthful (s i) (y i)) (a.val j) = true)
    (by
      intro κ ix j w z h
      exact request_pt (s := fun k => s (ix k)) (y := fun k => y (ix k))
        (z.comp (hU.pull ix)) (z.comp (hs.pull ix)) (z.comp (hd.pull ix)) (z.comp (hy.pull ix)) h)
  exact t.eq (by intro i; simp [Script.check,ScalePT.bit])

theorem check_pt {s : (i : ι) → Upper.ShortHeader.SeedAt (n i) (m i)}
    {e : (i : ι) → Script (scale (n i) (m i)) (scale (n i) (m i))} {y : ι → ℚ}
    (hn : PT R x (fun i => field (n i))) (hu : PT R x (fun i => ticks (scale (n i) (m i))))
    (hs : PT R x (fun i => (GramLP.seeds _ (zero_lt_one.trans (scale_gt (n i) (m i)))).code (s i)))
    (he : PT R x (fun i => script (e i))) (hy : PT R x (fun i => ratField (y i))) :
    PT R x (fun i => [Script.check (s i) (e i) (Upper.ShortHeader.point (n i) (y i))]) := by
  have d := (hn.addNat (b := fun _ => 2) (PT.const hn.input _)).tickClog
  exact check_number (y := fun i => Upper.ShortHeader.point (n i) (y i))
    hu hs d (hy.floorRat.modNat d.powTwo) he

end Probes
end IntervalSums.Machine
