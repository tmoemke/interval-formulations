/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWalkPlans

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Generating exactly the records visible to a pivot set -/
namespace IntervalSums.Machine.Physical.Walk
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Batch Budget Upper.Uniform Finset Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Words.Dimensions Single
variable {ι : Type} {R P L U a D s b : ι → ℕ} {x : ι → Machine.Tape}
    {K : (i : ι) → Finset (Fin (P i))} {t : (i : ι) → Plan (P i) (L i) (U i)}
    {i : (k : ι) → Fin (P k)} {j : (k : ι) → Fin (L k)}

theorem blank (hu : PT R x (fun k => ticks (U k))) :
    PT R x (fun k => Probes.request (Request.empty (U k))) := by
  have hh := GramLP.steps_pt hu.countNat
  have v := hh.writeVec (fun _ _ => id)
    (fun _ _ => vec (fun _ : Fin 3 => id) (fun _ => [false]))
    (fun _ _ _ hy _ => PT.const hy.input _)
  exact v.pair (PT.const hu.input [false])

theorem lookup (hu : PT R x (fun k => ticks (U k))) (hk : PT R x (fun k => mask (K k)))
    (ht : PT R x (fun k => label (t k))) (hi : PT R x (fun k => fin (i k)))
    (hj : PT R x (fun k => fin (j k))) :
    PT R x (fun k => Probes.request (atName (K k) (t k) (i k) (j k))) := by
  have c := ht.left
  unfold sorted vec at c
  have p := c.ordPos (j := fun k => (i k).castSucc) hi
  have q := c.ordPos (j := fun k => (i k).succ)
    (tick_add hi (b := fun _ => 1) (PT.const hi.input _))
  have g : PT R x (fun k => [decide ((j k).val < diff (t k).1 (i k))]) :=
    hj.countNat.ltNat (q.countNat.subNat p.countNat)
  have f : PT R x (fun k => Probes.request
      (if h : (j k).val < diff (t k).1 (i k) then (t k).2 (place (t k).1 (i k) (j k) h)
        else Request.empty (U k))) := by
    apply g.split
    · exact ((blank hu).pull Subtype.val).eq (fun k => by
        rw [dif_neg (of_decide_eq_false k.property)])
    · let ix := fun k : {k // decide ((j k).val < diff (t k).1 (i k)) = true} => k.val
      let z := fun k => place (t (ix k)).1 (i (ix k)) (j (ix k)) (of_decide_eq_true k.property)
      have v := ht.right.pull ix
      unfold vec at v
      exact (v.ordPos (j := z) ((tick_add p hj).pull ix)).eq (fun k => by
        dsimp only [ix,z]
        rw [dif_pos (of_decide_eq_true k.property)])
  apply ((mem_pt hk hi).ite f (blank hu)).eq
  intro k
  by_cases e : i k ∈ K k <;> simp [e,atName]

theorem expand_pt (hp : PT R x (fun k => ticks (P k))) (hl : PT R x (fun k => ticks (L k)))
    (hu : PT R x (fun k => ticks (U k))) (hk : PT R x (fun k => mask (K k)))
    (ht : PT R x (fun k => label (t k))) :
    PT R x (fun k => entries (expand (K k) (t k))) := by
  apply hp.writeVec
  intro κ ix i y hy hi
  apply (hy.comp (hl.pull ix)).writeVec
  intro τ iz j z hz hj
  have g := hz.comp (hy.pull iz)
  exact lookup (g.comp (hu.pull (ix ∘ iz))) (g.comp (hk.pull (ix ∘ iz)))
    (g.comp (ht.pull (ix ∘ iz))) (hz.comp (hi.pull iz)) hj

theorem values_pt {q : (k : ι) → Physical.Key (a k) (s k)}
    (ha : PT R x (fun k => ticks (a k))) (hs : PT R x (fun k => ticks (s k)))
    (hb : PT R x (fun k => ticks (b k))) (hu : PT R x (fun k => ticks (U k)))
    (hk : PT R x (fun k => mask (q k).val)) (h : Room R a D s b U)
    (hg : ∀ i, 0 < s i → 2^a i ≤ s i*2^b i) :
    PT R x (fun k => table (fun v => entries v.val) (values (q k) (b k) (U k) (hg k)).data) := by
  have hp := perfect_pt ha h.pivots
  have hm := kept_pt ha hk h.pivots
  apply image_pt (generate ha hs hb hu h) (fun _ _ _ e => Subtype.ext (entries_inj e))
  intro κ ix v y _ hy ht
  exact (expand_pt (hy.comp (hp.pull ix)) (hy.comp ((walks_pt hs hb).pull ix))
    (hy.comp (hu.pull ix)) (hy.comp (hm.pull ix)) ht).pair (PT.const ht.input [])

end
end IntervalSums.Machine.Physical.Walk
