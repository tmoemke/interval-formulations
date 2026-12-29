/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldSum
public import IntervalSums.MachineYieldOutput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The LP columns for anchor and shift fees and for overlap -/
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

namespace Request
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]

def fees (w : Bool) (M : ℕ) : (I × Bool) ⊕ Z → Test p.Tuple :=
  Incidence.feeTest p.m M (p.d.coords p.ε p.qs w) (p.d.level p.ε p.qs) p.d.endpoints
    (fun z => Literal.cut p.F z 1) p.F.level

def overlap : Site n p.model.H p.m ⊕ I × Bool → Test p.Tuple :=
  Incidence.overlap (p.d.level p.ε p.qs) p.d.endpoints

def side := pairKey p.key Single.flag
end Request

omit [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)] in
theorem sides (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (p i).side (prodOrder (p i).qs flags).data) := by
  have v := levels h
  unfold assoc at v
  have b := v.tabulate (fun i => (p i).key) v.localInput.left.left
  exact b.depProduct (PT.const h.input (table Single.flag flags.data))

omit [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)] in
theorem endpoint {j : (i : ι) → I i × Bool}
    (h : PT R x (fun i => (p i).input)) (hj : PT R x (fun i => (p i).side (j i))) :
    PT R x (fun i => ticks ((p i).d.endpoints (j i))) := by
  have b := (ScalarRaw.length (base_pt h)).count_bound
  have l := queryData (u := fun i => (j i).1) h hj.left
  have a : PT R x (fun i => field ((p i).d.endpoints (j i))) :=
    (hj.right.ite l.right.right.right l.right.right.left).eq (fun i => by
      cases j i with
      | mk u v => cases v <;> rfl)
  exact a.ticksNat (b.mono (fun i => by
    rw [(p i).d.endpoints_eq]
    split <;> exact Nat.le_of_lt_succ (Fin.isLt _)))

theorem fees (h : PT R x (fun i => (p i).input))
    (hw : PT R x (fun i => [w i])) (hM : PT R x (fun i => field (M i))) :
    Auxiliary R x p (fun i => (p i).fees (w i) (M i)) := by
  have d := sumRows (sides h) (addressTable h)
  have hn := ScalarRaw.length (base_pt h)
  have hm := depth_pt 17 (inverse h)
  have hH := planHeight h
  refine ⟨_,_,fun i => sum_inj
    (Catalog.pair_inj (p i).key_inj (by intro a b; simp [Single.flag]))
    (p i).address_inj,d,Family.intro d ?_⟩
  intro κ ix y j hy hj
  apply Ready.bySum hj
  · intro κ' f a eq ha
    simp only [eq,Request.fees,Incidence.feeTest,Incidence.slack]
    let q := fun i => p (ix (f i))
    have h' := (hy.pull f).comp (h.pull (ix ∘ f))
    exact Yield.anchorReader (level := fun i => (q i).d.level (q i).ε (q i).qs)
      (endpt := fun i => (q i).d.endpoints) (j := a)
      ((hy.pull f).comp (hn.pull (ix ∘ f))) ((hy.pull f).comp (hH.pull (ix ∘ f)))
      ((hy.pull f).comp (hm.pull (ix ∘ f))) ((hy.pull f).comp (hM.pull (ix ∘ f)))
      (level (p := q) (v := fun i => (a i).1) h' ha.left)
      (endpoint (p := q) h' ha) ha.right
      (Gate.Coords.fromRequest (p := q) h' ((hy.pull f).comp (hw.pull (ix ∘ f))))
  · intro κ' f z eq hz
    simp only [eq,Request.fees,Incidence.feeTest,Incidence.slack]
    let q := fun i => p (ix (f i))
    exact Yield.penaltyReader ((hy.pull f).comp (hH.pull (ix ∘ f)))
      ((hy.pull f).comp (hm.pull (ix ∘ f)))
      (addressCut (p := q) 1 ((hy.pull f).comp (hn.pull (ix ∘ f))) hz)
      (addressLevel (p := q) hz)

omit [∀ i, DecidableEq (Z i)] in
theorem overlap (h : PT R x (fun i => (p i).input)) :
    Auxiliary R x p (fun i => (p i).overlap) := by
  have hn := ScalarRaw.length (base_pt h)
  have hm := depth_pt 17 (inverse h)
  have hH := planHeight h
  have d := sumRows (Yield.sites_pt hn hH hm) (sides h)
  refine ⟨_,_,fun i => sum_inj Yield.site_inj
    (Catalog.pair_inj (p i).key_inj (by intro a b; simp [Single.flag])),
    d,Family.intro d ?_⟩
  intro κ ix y j hy hj
  apply Ready.bySum hj
  · intro κ' f G eq hg
    simp only [eq,Request.overlap,Incidence.overlap]
    exact Yield.siteReader ((hy.pull f).comp (hH.pull (ix ∘ f)))
      ((hy.pull f).comp (hm.pull (ix ∘ f))) hg
  · intro κ' f a eq ha
    simp only [eq,Request.overlap]
    let q := fun i => p (ix (f i))
    have h' := (hy.pull f).comp (h.pull (ix ∘ f))
    exact Yield.overlapReader (level := fun i => (q i).d.level (q i).ε (q i).qs)
      (endpt := fun i => (q i).d.endpoints) (j := a)
      ((hy.pull f).comp (hn.pull (ix ∘ f))) ((hy.pull f).comp (hH.pull (ix ∘ f)))
      ((hy.pull f).comp (hm.pull (ix ∘ f)))
      (level (p := q) (v := fun i => (a i).1) h' ha.left)
      (endpoint (p := q) h' ha).countNat

end
end IntervalSums.Machine.GramLP
