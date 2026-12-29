/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleVerify
public import IntervalSums.MachineSinglePanelKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The gate and mark factors for a panel of at most two answers -/
namespace IntervalSums.Machine.Single.Names
open Words.Dimensions Words.Threshold Comparison.Pivot.Band
open Anchor.Subdivision.Slice Anchor.Subdivision.Slice.Rational

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n a D d f k l r : ι → ℕ} {x : ι → Tape}
    {S : ι → Finset ℚ} {w : ι → ℚ} {c : ι → Rational.Cell}
    {e : (i : ι) → LeafName (n i) (D i) (f i)}
    {j : (i : ι) → Fin (perfect (a i)).size}
    {v : (i : ι) → Rational.Guess (n i) (S i)}

variable {u : (i : ι) → Marking (a i) (D i) (d i) (f i)}
    {T : ι → ℕ → ℚ}
    {b : (i : ι) → Panel.Lists (u i) (c i)}

def marked {a D d f : ℕ} (u : Marking a D d f) :=
  book (fun j => Frame.encode (Physical.leaf (u.2 j).1) (field (u.2 j).2.val))

theorem marked_pt (hu : PT R x (fun i => Physical.marking (u i))) :
    PT R x (fun i => marked (u i)) := by
  unfold Physical.marking at hu
  exact book_pt (en := fun _ => pairKey Physical.leaf (fun v => field v.val))
    (u := fun i => (u i).2) hu.right

theorem panelSites (hc : PT R x (fun i => Cells.code (c i)))
    (hu : PT R x (fun i => marked (u i))) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table ratField ((Panel.sites (u i) (c i)).sort (· ≤ ·))) := by
  unfold marked at hu
  exact sites_pt hc (project hu) hb

theorem panelFactor (ha : PT R x (fun i => ticks (a i)))
    (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hu : PT R x (fun i => marked (u i)))
    (hv : PT R x (fun i => Catalog.sorted (b i)))

    (hS : PT R x (fun i => table ratField ((Panel.sites (u i) (c i)).sort (· ≤ ·))))
    (hk : PT R x (fun i => ticks (k i))) (hw : PT R x (fun i => ratField (w i)))
    (hpow : Bound R (fun i => 2^a i)) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => ratField (Panel.factor (u i) (c i) (b i) (k i) (w i))) := by
  unfold Panel.factor
  apply priced
  apply (consistent_pt hS hv hk hw).andBit
  unfold marked at hu
  apply every hu
  intro κ ix y j hy hj he
  have rank := rank_pt (hy.comp (ha.pull ix)) hj (hpow.pull ix)
  have raw := raw_pt (hy.comp (hd.pull ix)) (hy.comp (hf.pull ix)) (hy.comp (hc.pull ix))
    he.left (hy.comp (hw.pull ix)) (hb.pull ix)
  exact (rank.countNat.decNatEq (hy.comp (hk.countNat.pull ix))).truth.impBit
    ((he.right.decNatEq raw).truth.iffBit (fun i => Fin.ext_iff.symm))

theorem panelReads (hT : Coordinates R x T) (ha : PT R x (fun i => ticks (a i)))
    (hD : PT R x (fun i => ticks (D i))) (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hu : PT R x (fun i => marked (u i)))
    (hS : PT R x (fun i => table ratField ((Panel.sites (u i) (c i)).sort (· ≤ ·))))
    (hpow : Bound R (fun i => 2^a i)) (hb : Bound R (fun i => 2^(f i+1))) :

    Reads R x a (fun i => (Panel.sites (u i) (c i)).card) (fun i => Panel.gate (u i) (c i))
      (fun i v j l => Panel.factor (u i) (c i) v j (T i l)) := by
  intro κ ix y v hy hv
  constructor
  · unfold Panel.gate
    apply priced
    unfold marked at hu
    exact verify_pt (hy.comp (ha.pull ix)) (hy.comp (hD.pull ix)) (hy.comp (hf.pull ix))
      (hy.comp (hc.pull ix)) (hy.comp (hS.pull ix)) hv
      (hy.comp ((project hu).pull ix)) (hpow.pull ix) (hb.pull ix)
  intro κ' l y' j w _ hy' hj hw
  let z := ix ∘ l
  have g := hy'.comp (hy.pull l)
  exact panelFactor (g.comp (ha.pull z)) (g.comp (hd.pull z)) (g.comp (hf.pull z))
    (g.comp (hc.pull z)) (g.comp (hu.pull z)) (hy'.comp (hv.pull l))
    (g.comp (hS.pull z)) hj (hT z _ _ g hw) (hpow.pull z) (hb.pull z)

theorem panelCard {a D d f : ℕ} (u : Marking a D d f) (c : Rational.Cell) :
    Fintype.card (Panel.Lists u c) ≤ (2^a)^8 := by
  have he := (card_eq (Panel.sites_eq u c)).trans_le (u.sites_bound c.real)
  refine (Fintype.card_le_of_injective
    (fun z : Panel.Lists u c => z.val) Subtype.val_injective).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,perfect_size,
    Nat.sub_add_cancel (Nat.two_pow_pos a)]
  exact Nat.pow_le_pow_right (by positivity) he

end IntervalSums.Machine.Single.Names

namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Comparison.Pivot.Band Anchor.Subdivision
open Words.Dimensions Words.Threshold

variable {a h l o N d f s b U : ι → ℕ} {r : (i : ι) → Fin (n i+1)}
    {p : (i : ι) → BlockPlan (n i)} {c : ι → Slice.Rational.Cell} {T : ι → ℕ → ℚ}
    {u : (i : ι) → Slice.Marking (a i) (N i) (d i) (f i)}
    {v : (i : ι) → Slice.Row (a i) (N i) (d i) (f i) (c i).real (s i) (b i) (U i)}
    {pos : ∀ i, 0 < U i} {t : (i : ι) → Comparison.Seed (U i) (pos i)}

theorem Ready.panel (hk : PT R x (fun i => ticks (k i)))
    (hr : PT R x (fun i => ticks (r i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hl : PT R x (fun i => ticks (l i))) (ho : PT R x (fun i => field (o i)))
    (hT : Coordinates R x T) (ha : PT R x (fun i => ticks (a i)))
    (hD : PT R x (fun i => ticks (N i))) (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hu : PT R x (fun i => Physical.marking (u i))) (hpow : Bound R (fun i => 2^a i))
    (hdepth : Bound R (fun i => 2^(f i+1))) :
    Ready R x (label) (fun i => Slice.Rational.Panel.reader (u i) (c i) (T i) (r i)
      (h i) (l i) (o i)) := by

  have h := Names.marked_pt hu
  have z := Names.panelSites hc h hdepth
  exact Ready.batch hk hr hh hl ho ha (perfect_pt ha hpow) (Names.site_size z)
    ((hpow.pow 8).mono (fun i => Names.panelCard (u i) (c i)))
    (Names.panelReads hT ha hD hd hf hc h z hpow hdepth)

end IntervalSums.Machine.Single
