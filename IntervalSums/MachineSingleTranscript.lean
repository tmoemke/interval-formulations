/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleReplies

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Boundary and response tests of a physical transcript row -/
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

variable {s b U : ι → ℕ} {u : (i : ι) → Row (a i) (D i) (d i) (f i)
      (c i).real (s i) (b i) (U i)}
    {pos : ∀ i, 0 < U i} {t : (i : ι) → Comparison.Seed (U i) (pos i)}
    {T : ι → ℕ → ℚ} {q : (i : ι) → Transcript.Lists (c i) (u i)}

noncomputable def kept {a D d f s b U : ℕ} {c : Anchor.Cell} (u : Row a D d f c s b U) :=
  book (fun j => Physical.leaf (u.2.1.val j))

theorem kept_pt (hu : PT R x (fun i => Physical.row (u i))) :
    PT R x (fun i => kept (u i)) := by
  unfold Physical.row at hu
  exact book_pt (en := fun _ => Physical.leaf) (u := fun i => (u i).2.1.val)
    hu.right.left

theorem transcriptSites (hc : PT R x (fun i => Cells.code (c i)))
    (hu : PT R x (fun i => kept (u i))) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table ratField ((Transcript.sites (c i) (u i)).sort (· ≤ ·))) := by
  unfold kept at hu
  apply (sites_pt hc hu hb).eq
  intro i
  unfold Transcript.sites
  rw [show keptFintype (perfect (a i)) (u i).1.val =
    (inferInstance : Fintype ((perfect (a i)).kept (u i).1.val)) from Subsingleton.elim _ _]
  rfl

theorem checked {p : ι → Prop} {d : ∀ i, Decidable (p i)} (h : TestsPT R x p) :
    PT R x (fun i => ratField (@ite ℚ (p i) (d i) 1 0)) := @priced ι R x p d h

private theorem price_bit (p : Prop) [Decidable p] :
    ratField (if p then 1 else 0) = if ScalePT.bit p then ratField 1 else ratField 0 := by
  by_cases hp : p <;> simp [hp]

private theorem checked_bit {p : ι → Prop} (h : TestsPT R x p) :
    PT R x (fun i => if ScalePT.bit (p i) then ratField 1 else ratField 0) :=
  h.ite (PT.const h.input (ratField 1)) (PT.const h.input (ratField 0))

theorem transcriptFactor (ha : PT R x (fun i => ticks (a i)))
    (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hU : PT R x (fun i => ticks (U i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hu : PT R x (fun i => Physical.row (u i)))
    (ht : PT R x (fun i => (GramLP.seeds (U i) (pos i)).code (t i)))
    (hv : PT R x (fun i => Catalog.sorted (q i)))
    (hS : PT R x (fun i => table ratField ((Transcript.sites (c i) (u i)).sort (· ≤ ·))))
    (hk : PT R x (fun i => ticks (k i))) (hw : PT R x (fun i => ratField (w i)))
    (hpow : Bound R (fun i => 2^a i)) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => ratField (Transcript.factor (c i) (u i) (t i) (q i) (k i) (w i))) := by
  have he := kept_pt hu
  unfold kept at he
  unfold Physical.row at hu
  simp only [Transcript.factor, price_bit]
  refine checked_bit ?_
  apply (consistent_pt hS hv hk hw).andBit
  apply every he
  intro κ ix y j hy hj hj'
  have rank := rank_pt (hy.comp (ha.pull ix)) hj (hpow.pull ix)
  have raw := raw_pt (hy.comp (hd.pull ix)) (hy.comp (hf.pull ix)) (hy.comp (hc.pull ix))
    hj' (hy.comp (hw.pull ix)) (hb.pull ix)
  apply (rank.countNat.decNatEq (hy.comp (hk.countNat.pull ix))).truth.impBit
  exact replies_pt (hy.comp (hU.pull ix)) (hy.comp (ht.pull ix))
    (hy.comp (hd.pull ix)) raw (hy.comp (hu.right.right.pull ix)) hj

theorem transcriptReads (hT : Coordinates R x T) (ha : PT R x (fun i => ticks (a i)))
    (hD : PT R x (fun i => ticks (D i))) (hd : PT R x (fun i => ticks (d i)))
    (hf : PT R x (fun i => ticks (f i))) (hU : PT R x (fun i => ticks (U i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hu : PT R x (fun i => Physical.row (u i)))
    (ht : PT R x (fun i => (GramLP.seeds (U i) (pos i)).code (t i)))
    (hS : PT R x (fun i => table ratField ((Transcript.sites (c i) (u i)).sort (· ≤ ·))))
    (hpow : Bound R (fun i => 2^a i)) (hb : Bound R (fun i => 2^(f i+1))) :
    Reads R x a (fun i => (Transcript.sites (c i) (u i)).card)
      (fun i => Transcript.gate (c i) (u i))
      (fun i v j l => Transcript.factor (c i) (u i) (t i) v j (T i l)) := by
  intro κ ix y v hy hv
  constructor
  · simp only [Transcript.gate, price_bit]
    refine checked_bit ?_
    have hm := kept_pt hu
    unfold kept at hm
    exact verify_pt (hy.comp (ha.pull ix)) (hy.comp (hD.pull ix)) (hy.comp (hf.pull ix))
      (hy.comp (hc.pull ix)) (hy.comp (hS.pull ix)) hv
      (hy.comp (hm.pull ix)) (hpow.pull ix) (hb.pull ix)
  intro κ' l y' j w _ hy' hj hw
  let z := ix ∘ l
  have g := hy'.comp (hy.pull l)

  exact transcriptFactor (g.comp (ha.pull z)) (g.comp (hd.pull z)) (g.comp (hf.pull z))
    (g.comp (hU.pull z)) (g.comp (hc.pull z)) (g.comp (hu.pull z)) (g.comp (ht.pull z))
    (hy'.comp (hv.pull l)) (g.comp (hS.pull z)) hj (hT z _ _ g hw)
    (hpow.pull z) (hb.pull z)

end IntervalSums.Machine.Single.Names
