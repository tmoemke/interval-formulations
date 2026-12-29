/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleRelay

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Looping over active distances, depths, slots and roles
-/
namespace IntervalSums.Machine
open Enumerate Packets Protocol Geometry Words.Dimensions Words.Threshold

variable {ι : Type} {R n H e m k d l j u v r : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {tag : (i : ι) → Protocol.Tag (n i) (m i)}
    [∀ i, Fintype (Z i)]

theorem PT.checkLive (hm : PT R x (fun i => ticks (m i)))
    (he : PT R x (fun i => ticks (e i)))
    (f : ι → ℕ → ℕ → Fin 96 → Fin 3 → Prop)
    (test : ∀ {κ : Type} (ix : κ → ι) (k d : κ → ℕ) (p : Fin 96) (t : Fin 3) (y : κ → Tape),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun v => ticks (k v)) →
      PT (R ∘ ix) y (fun v => ticks (d v)) →
      (∀ v, k v < Full.cap (m (ix v))) →
      (∀ v, d v ≤ k v + (m (ix v) - k v/2)) →
      TestsPT (R ∘ ix) y (fun v => f (ix v) (k v) (d v) p t)) :
    TestsPT R x (fun i => ∀ k d, live (m i) (e i) k d → ∀ p t, f i k d p t) := by
  let pred := fun i k => ∀ d < k + (m i - k/2) + 1,
    k ≤ e i + d → ∀ p t, f i k d p t
  apply (hm.scalarCap.everyRange pred ?_).iffBit
  · intro i
    exact ⟨fun h k d a => h k a.1 d (Nat.lt_succ_of_le a.2.2) a.2.1,
      fun h k hk d hd z => h k d ⟨hk,z,Nat.le_of_lt_succ hd⟩⟩
  intro κ ix a y ha base ka
  have dep := (tick_add ka (tick_sub (base.comp (hm.pull ix)) (Catalog.half_pt ka))).tickNext
  apply dep.everyRange
  intro ρ jx b z hb prev db
  have level := prev.comp ((base.comp (he.pull ix)).pull jx)
  have k := prev.comp (ka.pull jx)
  have cmp := k.countNat.decNatLe (tick_add level db).countNat
  apply cmp.truth.impBit
  apply PT.fixedAll _ prev.input
  intro p
  apply PT.fixedAll _ prev.input
  intro t
  exact test (ix ∘ jx) (a ∘ jx) b p t z (prev.comp (base.pull jx)) k db
    (fun v => ha (jx v)) (fun v => Nat.le_of_lt_succ (hb v))

theorem PT.checkCorrect (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => Catalog.tag (tag i)))
    (he : PT R x (fun i => ticks (e i))) (hl : PT R x (fun i => ticks (l i)))
    (hu : PT R x (fun i => ticks (u i))) :
    TestsPT R x (fun i => Protocol.correct (P i) (L i) (w i) (tag i) .leaf (e i) (l i) (u i)) := by
  unfold Protocol.correct
  apply hm.checkLive he
  intro κ ix a b p t y base ka db ha hb
  have size := base.comp (hn.pull ix)
  have ht' := base.comp (ht.pull ix)
  have hm' := base.comp (hm.pull ix)
  have he' := base.comp (he.pull ix)
  have hl' := base.comp (hl.pull ix)
  have h' := base.comp (h.pull ix)
  have g := PT.tagTask p t (fun v => P (ix v)) (fun v => L (ix v))
    (fun v => w (ix v)) (fun v => l (ix v)) ht' hm' he' ka db ha hb
  have left := h'.tagRead size hm' ht' he' hl' ka db ha hb hl'
  have right := h'.tagRead size hm' ht' he' hl' ka db ha hb (base.comp (hu.pull ix))
  exact PT.holdsLeaf (l := l ∘ ix) (u := u ∘ ix) (e ∘ ix) g left right

end IntervalSums.Machine
