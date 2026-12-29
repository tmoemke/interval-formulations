/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a raw source from the joint equations

Fix a full descriptor and a probe record. Positive raw entries have the
cell names prescribed by that descriptor. A deletion summing over names
and numbers therefore reduces to summing over the missing number alone.
We use the original joint entries as indices for the raw source.
-/
namespace IntervalSums.Comparison.Pivot.Band.Indexed
open Finset Classical Labels.Multi Labels.Multi.Joint Labels.Multi.Experiment
  Anchor.Search Requests Batch Flow.Transcript Adaptive
noncomputable section

variable {m d U b s h : ℕ} {hU : 0 < U} {x : Requests} {Z : Type}
    [Fintype Z] [Nonempty Z] (G : Cells Z m d) (A : Cells.Admission x Z)
    (t : Seed U hU)

abbrev RawCode (s b U h : ℕ) :=
  Keys x h d Z × Index x s b U (G.Descriptor A)

namespace RawCode

variable {G A t} {w : RawCode G A s b U h → ℝ}
    (hw : Joint.Feasible (localSpace G A t s b h) w)
    (hs : (univ : Finset (Fin x.size)).card ≤ s) (hh : 2 ≤ h)
    (v : G.Descriptor A univ) (r : Budget.Entry x.size (walks s b) (steps U))

def blank (x : Requests) (h d : ℕ) (Z : Type) : Keys x h d Z :=
  Panel.encode h ∅ (fun i => False.elim (notMem_empty _ i.property))

def one (i : Fin x.size) (y : Number d) (_ : ({i} : Finset (Fin x.size))) :=
  (G.name A univ v i, y)

def two (i j : Fin x.size) (y z : Number d) (k : ({i,j} : Finset (Fin x.size))) :=
  (G.name A univ v k.val, if k.val = i then y else z)

theorem visible_full (hr : r ∈ available x s b U) : r ∈ visible x s b U univ := by
  refine mem_filter.mpr ⟨hr,fun i hi => (hi ?_).elim⟩
  simpa [viewSlots] using x.subset_kept univ (mem_univ i.1.1)

include hw in
theorem panel (u : Index x s b U (G.Descriptor A)) :
    Panel.Legal x.leftOf (rawRead G) (fun c => w (c,u)) :=
  ⟨hw.eqs.1.1 u,fun _ => hw.nonneg _⟩

include hw hs in
theorem positive (hr : r ∈ available x s b U) {K : Finset (Fin x.size)} (hk : K.card ≤ h)
    (y : K → Z × Number d)
    (hp : 0 < w (Panel.encode h K y, pack s b U univ v r)) :
    (∀ i j : K, x.leftOf i.val j.val → (y i).1 = (y j).1 → (y i).2 ≤ (y j).2) ∧
    ∀ i : K, (y i).1 = G.name A univ v i.val ∧
      ∀ l j q p, r ((i.val,l),j) = some (q,p) → p = truthful t (y i).2 q := by
  have ha : agrees G A t (Panel.encode h K y, pack s b U univ v r) :=
    by_contra fun hn => hp.ne' (hw.eqs.2 _ hn)
  simp only [Panel.encode, dif_pos hk, pack, dif_pos hs, dif_pos (visible_full r hr), agrees] at ha
  exact ⟨ha.1,fun i => ha.2 i (x.subset_kept univ (mem_univ _))⟩

private theorem extensions {P R Y : Type} [Fintype R] [Fintype Y] {K J : Finset P}
    (sub : K ⊆ J) (j : J) (cover : ∀ i : J, i.val ≠ j.val → i.val ∈ K)
    (y : K → Y) (e : R → J → Y) (val : R → Y) (hv : Function.Injective val)
    (keep : ∀ u, rawRestrict sub (e u) = y) (at_j : ∀ u, e u j = val u)
    (f : (J → Y) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (ha : ∀ z, 0 < f z → ∃ u, z j = val u) :
    ∑ u, f (e u) = ∑ z with rawRestrict sub z = y, f z := by
  have inj : Function.Injective e := by
    intro u z he
    have eq := congrFun he j
    rw [at_j,at_j] at eq
    exact hv eq
  rw [← sum_image (f := f) inj.injOn]
  apply sum_subset
  · intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,keep u⟩
  intro z hz hn
  apply le_antisymm _ (hf z)
  apply le_of_not_gt
  intro hp
  obtain ⟨u,hj⟩ := ha z hp
  apply hn
  refine mem_image.mpr ⟨u,mem_univ _,?_⟩
  funext i
  by_cases he : i.val = j.val
  · rw [Subtype.ext he,at_j,← hj]
  · have eq := (keep u).trans (mem_filter.mp hz).2.symm
    exact congrFun eq ⟨i.val,cover i he⟩

include hw hs in
/-- The extension inserts one raw number at a known cell. Other names
are excluded by the joint checks, including at a zero-mass descriptor. -/
theorem sum_insert (hr : r ∈ available x s b U) {K J : Finset (Fin x.size)}
    (sub : K ⊆ J) (cap : J.card ≤ h) (j : J) (cover : ∀ i : J, i.val ≠ j.val → i.val ∈ K)
    (y : K → Z × Number d) (e : Number d → J → Z × Number d)
    (keep : ∀ u, rawRestrict sub (e u) = y) (at_j : ∀ u, e u j = (G.name A univ v j.val,u)) :
    ∑ u, w (Panel.encode h J (e u), pack s b U univ v r) =
      w (Panel.encode h K y, pack s b U univ v r) := by
  exact (extensions sub j cover y e (fun u => (G.name A univ v j.val,u))
    (fun _ _ h => (Prod.mk.inj h).2) keep at_j
    (fun z => w (Panel.encode h J z, pack s b U univ v r)) (fun _ => hw.nonneg _)
    (fun z hp => ⟨(z j).2,Prod.ext ((positive hw hs v r hr cap z hp).2 j).1 rfl⟩)).trans
      ((panel hw (pack s b U univ v r)).marginals sub ((card_le_card sub).trans cap) cap y)

private theorem pair_cap (i j : Fin x.size) (hh : 2 ≤ h) :
    ({i,j} : Finset (Fin x.size)).card ≤ h := by
  refine (card_insert_le _ _).trans ?_
  simpa only [card_singleton] using hh

include hw hs hh in
theorem row (hr : r ∈ available x s b U) (i j : Fin x.size) (hne : i ≠ j) (y : Number d) :
    ∑ z, w (Panel.encode h {i,j} (two v i j y z),pack s b U univ v r) =
      w (Panel.encode h {i} (one v i y),pack s b U univ v r) := by
  refine sum_insert hw hs v r hr (by simp) (pair_cap i j hh) ⟨j,by simp⟩ ?_
    (one v i y) (two v i j y) ?_ ?_
  · intro k hk
    exact mem_singleton.mpr ((mem_insert.mp k.property).resolve_right
      (fun he => hk (mem_singleton.mp he)))
  · intro u
    funext k
    simp [rawRestrict,two,one,mem_singleton.mp k.property]
  · intro u
    simp [two,hne.symm]

include hw hs hh in
theorem col (hr : r ∈ available x s b U) (i j : Fin x.size) (hne : i ≠ j) (z : Number d) :
    ∑ y, w (Panel.encode h {i,j} (two v i j y z),pack s b U univ v r) =
      w (Panel.encode h {j} (one v j z),pack s b U univ v r) := by
  refine sum_insert hw hs v r hr (by simp) (pair_cap i j hh) ⟨i,by simp⟩ ?_
    (one v j z) (fun u => two v i j u z) ?_ ?_
  · intro k hk
    exact (mem_insert.mp k.property).resolve_left hk
  · intro u
    funext k
    simp [rawRestrict,two,one,mem_singleton.mp k.property,hne.symm]
  · intro u
    simp [two]

end RawCode

open RawCode

variable {G A t} {w : RawCode G A s b U h → ℝ}
    (hw : Joint.Feasible (localSpace G A t s b h) w)
    (hs : (univ : Finset (Fin x.size)).card ≤ s) (hh : 2 ≤ h)
    (v : G.Descriptor A univ)

/-- Keep the descriptor fixed while refining the probe record. Both
single and pair masses are entries of the original joint table. -/
def sourceRaw : SourceRaw (RawCode G A s b U h) x s b d t (G.name A univ v) where
  W := {
    mass := w
    nonneg := hw.nonneg
    legal := fun c {D} next => ∃ _ft : Fintype D, (∑ a, w (next a)) = w c
    marginal := by
      rintro c D inst next ⟨ft,he⟩
      cases Subsingleton.elim inst ft
      exact he }
  zero := (Panel.invalid,none)
  hz := (RawCode.panel hw none).zero
  single i y r := (Panel.encode h {i} (one v i y),pack s b U univ v r)
  pair i j y z r := (Panel.encode h {i,j} (two v i j y z),pack s b U univ v r)
  legal := by
    intro i y r hr k hk q hq
    have he : Identities (G.forget A)
        (fun u => w (Panel.encode h {i} (one v i y),u)) := hw.eqs.1.2 _
    exact ⟨inferInstance, he.refine _ hs v r (visible_full r hr) k hk q
      (fun a => visible_full _ (hq a))⟩
  law := by
    intro i j hij _
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    exact ⟨fun y r hr => row hw hs hh v r hr i j hne y,
      fun z r hr => col hw hs hh v r hr i j hne z⟩
  order := by
    intro i j hij hc y z r hr hp
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    have h := (positive hw hs v r hr (pair_cap i j hh) (two v i j y z) hp).1
      ⟨i,by simp⟩ ⟨j,by simp⟩ hij hc
    simpa [two,hne.symm] using h
  agrees := by
    intro i y r hr hp
    have hk : ({i} : Finset (Fin x.size)).card ≤ h := by simp; omega
    exact ((positive hw hs v r hr hk (one v i y) hp).2 ⟨i,by simp⟩).2

/-- Deleting the single mark recovers the full descriptor and probe
entry with the empty raw request. -/
theorem sourceRaw_total (i : Fin x.size) (r : Budget.Entry x.size (walks s b) (steps U))
    (hr : r ∈ available x s b U) :
    let L := sourceRaw hw hs hh v
    ∑ y, L.W.mass (L.single i y r) = w (RawCode.blank x h d Z,pack s b U univ v r) := by
  have hk : ({i} : Finset (Fin x.size)).card ≤ h := by simp; omega
  refine sum_insert hw hs v r hr (empty_subset _) hk ⟨i,by simp⟩ ?_
    (fun k => False.elim (notMem_empty _ k.property)) (one v i) ?_ (fun _ => rfl)
  · intro k hn
    exact (hn (mem_singleton.mp k.property)).elim
  · intro u
    funext k
    exact (notMem_empty _ k.property).elim

/-- The row system with no raw keys exposed. -/
def unmarked : Rows (Index x s b U (G.Descriptor A)) x s b U (G.Descriptor A) :=
  rows (G.forget A) (fun u => w (RawCode.blank x h d Z,u))
    ⟨fun _ => hw.nonneg _,hw.eqs.1.2 _⟩

/-- This includes the empty probe record. Invalid records have zero mass
both before and after the raw mark is deleted. -/
theorem sourceRaw_sum (i : Fin x.size) (r : Budget.Entry x.size (walks s b) (steps U)) :
    let L := sourceRaw hw hs hh v
    ∑ y, L.W.mass (L.single i y r) = w (RawCode.blank x h d Z,pack s b U univ v r) := by
  by_cases hr : r ∈ available x s b U
  · exact sourceRaw_total hw hs hh v i r hr
  have hn : r ∉ visible x s b U univ := fun hv => hr (mem_filter.mp hv).1
  have he : pack s b U univ v r = none := by simp [pack,hn]
  have hz (c : Keys x h d Z) : w (c,none) = 0 :=
    (show Identities (G.forget A) (fun u => w (c,u)) from hw.eqs.1.2 c).zero
  change ∑ y, w (Panel.encode h {i} (one v i y),pack s b U univ v r) =
    w (RawCode.blank x h d Z,pack s b U univ v r)
  simp only [he,hz,sum_const_zero]

/-- Summing the raw numbers after an adaptive read gives the proxy
experiment's weight at that same reply vector. -/
theorem sourceRaw_mass_total {a : ℕ} (F : Scale x m a b s)
    (P : ∀ K, G.Descriptor A K → Fin x.size → Rule d)
    (z : Replies x.size (walks s b) U) (i : Fin x.size) :
    ∑ y, (sourceRaw hw hs hh v).mass (P univ v) F hs z i y =
      wt (unmarked hw) t F P univ v z := by
  rw [wt,dif_pos hs]
  let R := observed (P univ v) t F hs z
  let L := sourceRaw hw hs hh v
  let M := unmarked hw
  change ∑ y, L.W.mass (Padding.pack 0 (L.single i y) L.zero R) =
    M.W.mass (Padding.pack 0 (M.entry univ v) M.zero R)
  by_cases hv : Padding.valid 0 R
  · simp only [Padding.pack,if_pos hv]
    exact sourceRaw_sum hw hs hh v i _
  simp [Padding.pack,hv,L.hz,M.hz]

end
end IntervalSums.Comparison.Pivot.Band.Indexed
