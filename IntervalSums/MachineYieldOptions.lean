/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldPairTags
public import IntervalSums.MachineYieldSiteReader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The four site choices attached to a compressed tag -/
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

theorem matches_pt (b c : Bool) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hg : PT R x (fun i => site (G i))) :
    Single.Ready R x (label) (fun i => Literal.matchesSite (t i) (h i) b c (G i)) := by
  have g := hg
  unfold site Single.span pairKey Catalog.fin at g
  have r := g.right.right.right.right
  have f := dir_eq g.right.left (b := fun _ => if c then some b else none) (PT.const hm.input _)
  have hc := (r.left.countNat.decNatLe ht.countNat).decAnd (ht.countNat.decNatLe r.right.countNat)
  have pos := (PT.const hm.input (field 0)).ltNat hm.countNat
  have ok := pos.decAnd ((g.left.countNat.decNatEq hh.countNat).decAnd (f.decAnd hc))
  unfold Literal.matchesSite
  exact Prepared.scale (siteReader hH hm hg) (indicator_pt ok)

theorem candidate {v : (i : ι) → Option (Site (n i) (H i) (m i))} (b c : Bool)
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hg : PT R x (fun i => Catalog.opt site (v i))) :
    Single.Ready R x (label) (fun i => Literal.candidate (t i) (h i) b c (v i)) := by
  apply Ready.byOption hg
  · intro κ ix eq
    simp only [eq,Literal.candidate]
    refine Ready.minus (Ready.total ((sites_pt hn hH hm).pull ix) (fun _ => site_inj) ?_)
    intro κ' l y j hy hj
    exact matches_pt b c (hy.comp (hH.pull (ix ∘ l))) (hy.comp (hm.pull (ix ∘ l)))
      (hy.comp (ht.pull (ix ∘ l))) (hy.comp (hh.pull (ix ∘ l))) hj
  · intro κ ix s eq hs
    simp only [eq,Literal.candidate]
    exact matches_pt b c (hH.pull ix) (hm.pull ix) (ht.pull ix) (hh.pull ix) hs

variable {τ : (i : ι) → PairTag (n i) (H i) (m i)}

theorem options_pt (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hg : PT R x (fun i => named (τ i))) :
    Single.Ready R x (label) (fun i => Literal.optionsTest (t i) (h i) (τ i)) := by
  unfold named at hg
  have f := fun b c => candidate (P := P) (X := X) (δ := δ) (k := k) (D := D) (sk := sk)
    (ak := ak) b c hn hH hm ht hh (atSide (atSide hg.right.left b) c)
  exact (f false false).both (f false true) |>.both ((f true false).both (f true true))

end
end IntervalSums.Machine.Yield
