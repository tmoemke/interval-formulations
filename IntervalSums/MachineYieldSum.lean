/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldCharge
public import IntervalSums.MachineLPAddress

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling the two sums of site charges -/
namespace IntervalSums.Machine.Yield
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram TurnRead.Physical.Direct Single Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n H D k m M h : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
    {G : (i : ι) → Site (n i) (H i) (m i)}
    {t : (i : ι) → Fin (n i+1)}

local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

variable {j : (i : ι) → I i × Bool} {level : (i : ι) → I i → ℕ}
    {endpt : (i : ι) → I i × Bool → ℕ} {T : ι → ℕ → ℕ → ℚ}

theorem anchorReader (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => field (M i)))
    (hl : PT R x (fun i => ticks (level i (j i).1)))
    (ha : PT R x (fun i => ticks (endpt i (j i)))) (hb : PT R x (fun i => [(j i).2]))
    (ht : Gate.Coords R x T) :
    Prepared R x (label) (fun i => Incidence.anchor id
      (Incidence.activated (m i) (M i) (T i) (level i) (endpt i) (j i))) := by
  have g := sites_pt hn hH hm
  unfold Incidence.anchor Incidence.total
  refine Prepared.plus (Prepared.constant ((PT.const hm.input (ratField 18)).divRat
    (Cells.two_pt hm))) (Prepared.sumOf g (fun _ => site_inj) (Family.intro g ?_))
  intro κ ix y G hy hg
  have m' := hy.comp (hm.pull ix)
  have hc := active_pt (level := fun i => level (ix i)) (endpt := fun i => endpt (ix i))
    (j := fun i => j (ix i)) (T := T ∘ ix) m' (hy.comp (hM.pull ix))
    (hy.comp (hl.pull ix)) (hy.comp (ha.pull ix)) (hy.comp (hb.pull ix)) hg
    ((ht.move ix hy).row hg.left)
  have d := Cells.two_pt (tick_sub m' (Catalog.half_pt hg.right.right.left))
  have c := ((PT.const hg.input (ratField 1)).divRat d).negRat
  apply Prepared.scale (siteReader (hy.comp (hH.pull ix)) m' hg)
  exact (hc.ite c (PT.const hg.input (ratField 0))).eq (fun i => by dsimp only [Function.comp_apply]; split <;> rfl)

theorem overlapReader (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hl : PT R x (fun i => ticks (level i (j i).1)))
    (ha : PT R x (fun i => field (endpt i (j i)))) :
    Single.Ready R x (label) (fun i => Incidence.overlap (m := m i)
      (level i) (endpt i) (.inr (j i))) := by
  have g := sites_pt hn hH hm
  have c := tick_mul (a := fun _ => 60) (PT.const hn.input _)
    (tick_add (tick_add hn (b := fun _ => 2) (PT.const hn.input _)).countNat.tickClog
      (b := fun _ => 10) (PT.const hn.input _))
  have d : PT R x (fun i => table Catalog.fin (finOrder (60 * (Nat.clog 2 (n i+2)+10))).data) :=
    c.finRows
  unfold Single.Ready Incidence.overlap Signed.Gram.test
  dsimp only
  refine Prepared.plus (Prepared.sumOf d (fun _ => Catalog.fin_inj) (Family.intro d ?_))
    (Prepared.sumOf g (fun _ => site_inj) (Family.intro g ?_))
  · intro κ ix y u hy _
    exact Prepared.constant (c := fun _ => 1) (PT.const hy.input _)
  · intro κ ix y G hy hg
    exact Prepared.scale (siteReader (hy.comp (hH.pull ix)) (hy.comp (hm.pull ix)) hg)
      (used_pt (level := fun i => level (ix i)) (endpt := fun i => endpt (ix i))
        (j := fun i => j (ix i)) (hy.comp (hl.pull ix)) (hy.comp (ha.pull ix)) hg).negRat

end
end IntervalSums.Machine.Yield
