/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandRestriction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common probe names across walk budgets

Write a probe as a pivot, a natural walk number, and a slot in the walk.
Extend a finite record by empty answers, without renumbering any walk.
A record belongs to a local table exactly when every walk has a legal
request, a vector of prefixes covers its support within both budgets,
and all its answers are on retained pivots.
-/
namespace IntervalSums.Comparison.Pivot.Band.Stable
open Classical Finset Batch Anchor.Search Requests Adaptive
noncomputable section

abbrev Address (P T : ℕ) := (Fin P × ℕ) × Slot T
abbrev Entry (P T : ℕ) := Record (Address P T) (Probe T) Reply

variable {P R R' v v' T h : ℕ}

local instance : DecidableEq (Slot T → Option (Probe T × Reply)) :=
  fun f g => decidable_of_iff (∀ u, f u = g u) funext_iff.symm

def address (j : Budget.Name P R × Slot T) : Address P T :=
  ((j.1.1,j.1.2.val),j.2)

theorem address_injective : Function.Injective (address (P := P) (R := R) (T := T)) := by
  rintro ⟨⟨i,u⟩,j⟩ ⟨⟨k,w⟩,l⟩ he
  simpa [address,Fin.ext_iff] using he

def extend (r : Budget.Entry P R T) : Entry P T := fun j =>
  if hr : j.1.2 < R then r ((j.1.1,⟨j.1.2,hr⟩),j.2) else none

def trim (R : ℕ) (r : Entry P T) : Budget.Entry P R T := fun j => r (address j)

@[simp] theorem extend_address (r : Budget.Entry P R T) (j : Budget.Name P R × Slot T) :
    extend r (address j) = r j := by simp [extend,address]

@[simp] theorem trim_extend (r : Budget.Entry P R T) : trim R (extend r) = r :=
  funext (extend_address r)

theorem extend_injective : Function.Injective (extend (P := P) (R := R) (T := T)) :=
  Function.LeftInverse.injective (trim_extend (P := P) (R := R) (T := T))

def embedding (P R T : ℕ) : Budget.Entry P R T ↪ Entry P T :=
  ⟨extend,extend_injective⟩

theorem extend_trim (r : Entry P T) (hr : ∀ i j u, R ≤ j → r ((i,j),u) = none) :
    extend (trim R r) = r := by
  funext j
  unfold extend
  split
  · rfl
  · exact (hr _ _ _ (le_of_not_gt ‹_›)).symm

/-- All probes in one walk use one path code. The optional reply mask
may leave holes anywhere on that path. -/
def Legal (h : ℕ) (r : Entry P T) : Prop :=
  ∀ i j, (fun u => r ((i,j),u)) ∈ requests h T

def Covers (l : Fin P → ℕ) (r : Entry P T) : Prop :=
  ∀ i j u, l i ≤ j → r ((i,j),u) = none

def Fits (R v : ℕ) (r : Entry P T) : Prop :=
  ∃ l ∈ Budget.sparseShapes P R v, Covers l r

def sparse (P R v h T : ℕ) :=
  (Budget.sparse P R v h T).map (embedding P R T)

@[simp] theorem sparse_card (P R v h T : ℕ) :
    (sparse P R v h T).card = (Budget.sparse P R v h T).card := card_map _

private theorem blank_request (h T : ℕ) :
    (fun _ => none) ∈ requests h T := by
  rw [requests, mem_image]
  refine ⟨(fun _ => (false,false,false),fun _ => none),mem_univ _,?_⟩
  rfl

theorem sparse_spec {r : Budget.Entry P R T} (hr : r ∈ Budget.sparse P R v h T) :
    Legal h (extend r) ∧ Fits R v (extend r) := by
  obtain ⟨l,hl,hb⟩ := mem_biUnion.mp hr
  obtain ⟨z,_,rfl⟩ := mem_image.mp hb
  constructor
  · intro i j
    by_cases hj : j < R
    · by_cases hi : (i,⟨j,hj⟩) ∈ Budget.active R l
      · simpa only [extend,dif_pos hj,Budget.assemble,dif_pos hi] using (z ⟨_,hi⟩).property
      simpa only [extend,dif_pos hj,Budget.assemble,dif_neg hi] using blank_request h T
    simpa only [extend,dif_neg hj] using blank_request h T
  refine ⟨l,hl,?_⟩
  intro i j u hj
  by_cases hh : j < R
  · have hi : (i,⟨j,hh⟩) ∉ Budget.active R l := by simp [Budget.active,not_lt.mpr hj]
    simp only [extend,dif_pos hh,Budget.assemble,dif_neg hi]
  simp [extend,hh]

theorem Fits.extend_trim {r : Entry P T} (hf : Fits R v r) :
    extend (trim R r) = r := by
  obtain ⟨l,hl,hc⟩ := hf
  apply Stable.extend_trim
  intro i j u hj
  have he := (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (Budget.mem_sparseShapes.mp hl).1
  exact hc i j u (he.trans hj)

theorem mem_sparse {r : Entry P T} :
    r ∈ sparse P R v h T ↔ Legal h r ∧ Fits R v r := by
  constructor
  · intro hr
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hr
    exact sparse_spec hq
  rintro ⟨hleg,hfit⟩
  refine mem_map.mpr ⟨trim R r,?_,hfit.extend_trim⟩
  obtain ⟨l,hl,hc⟩ := hfit
  obtain ⟨hs,hv⟩ := Budget.mem_sparseShapes.mp hl
  refine Budget.sparse_member l hs hv _ (fun i _ => hleg i.1 i.2) ?_
  intro i hi u
  exact hc _ _ _ (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))

/-- Preserve each answer in the mask verbatim. -/
def mask (A : Address P T → Prop) (r : Entry P T) : Entry P T :=
  fun j => if A j then r j else none

theorem Legal.mask {r : Entry P T} (hleg : Legal h r) (A : Address P T → Prop) :
    Legal h (mask A r) := by
  intro i j
  have hh := hleg i j
  rw [requests, mem_image] at hh ⊢
  obtain ⟨⟨o,w⟩,_,he⟩ := hh
  refine ⟨(o,fun u => if A ((i,j),u) then w u else none),mem_univ _,?_⟩
  funext u
  by_cases ha : A ((i,j),u)
  · simpa only [Stable.mask,if_pos ha,decode] using congrFun he u
  simp [Stable.mask,decode,ha]

theorem Fits.mask {r : Entry P T} (hf : Fits R v r) (A : Address P T → Prop) :
    Fits R v (mask A r) := by
  obtain ⟨l,hl,hc⟩ := hf
  exact ⟨l,hl,fun i j u hj => by simp [Stable.mask,hc i j u hj]⟩

variable {x : Requests} {s b U s' b' : ℕ} {K J : Finset (Fin x.size)}

def visible (x : Requests) (s b U : ℕ) (K : Finset (Fin x.size)) :=
  (Band.visible x s b U K).map (embedding x.size (walks s b) (steps U))

@[simp] theorem visible_card (x : Requests) (s b U : ℕ) (K : Finset (Fin x.size)) :
    (visible x s b U K).card = (Band.visible x s b U K).card := card_map _

def Confined (K : Finset (Fin x.size)) (r : Entry x.size T) : Prop :=
  ∀ i ∉ x.kept K, ∀ j u, r ((i,j),u) = none

theorem mem_visible {r : Entry x.size (steps U)} :
    r ∈ visible x s b U K ↔
      Legal (Nat.clog 2 U) r ∧ Fits (walks s b) (picks s b) r ∧ Confined K r := by
  constructor
  · intro hr
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hr
    obtain ⟨hsp,hc⟩ := mem_filter.mp hq
    refine ⟨(sparse_spec hsp).1,(sparse_spec hsp).2,?_⟩
    intro i hi j u
    change extend q ((i,j),u) = none
    unfold extend
    split
    · exact hc _ (by simp [viewSlots,hi])
    rfl
  rintro ⟨hleg,hfit,hc⟩
  obtain ⟨q,hq,he⟩ := mem_map.mp (mem_sparse.mpr ⟨hleg,hfit⟩)
  refine mem_map.mpr ⟨q,mem_filter.mpr ⟨hq,?_⟩,he⟩
  intro j hj
  have hi : j.1.1 ∉ x.kept K := fun h => hj (by simp [viewSlots,h])
  rw [← extend_address q j]
  change extend q = r at he
  rw [he]
  exact hc _ hi _ _

@[simp] theorem extend_visible_iff {r : Budget.Entry x.size (walks s b) (steps U)} :
    extend r ∈ visible x s b U K ↔ r ∈ Band.visible x s b U K := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_map.mp h
    rwa [← extend_injective he]
  exact fun h => mem_map.mpr ⟨r,h,rfl⟩

theorem trim_visible {r : Entry x.size (steps U)} (hr : r ∈ visible x s b U K) :
    trim (walks s b) r ∈ Band.visible x s b U K := by
  rw [← extend_visible_iff,(mem_visible.mp hr).2.1.extend_trim]
  exact hr

theorem mask_visible {r : Entry x.size (steps U)} (hr : r ∈ visible x s b U K)
    (A : Address x.size (steps U) → Prop) : mask A r ∈ visible x s b U K := by
  obtain ⟨hl,hf,hc⟩ := mem_visible.mp hr
  exact mem_visible.mpr ⟨hl.mask A,hf.mask A,fun i hi j u => by simp [mask,hc i hi j u]⟩

/-- Drop precisely the pivots outside the smaller ancestor closure. -/
def restrict (K : Finset (Fin x.size)) (r : Entry x.size T) : Entry x.size T :=
  mask (fun j => j.1.1 ∈ x.kept K) r

theorem restrict_confined (K : Finset (Fin x.size)) (r : Entry x.size T) :
    Confined K (restrict K r) := by
  intro i hi j u
  simp [restrict,mask,hi]

theorem restrict_id {r : Entry x.size T} (hr : Confined K r) : restrict K r = r := by
  funext j
  unfold restrict mask
  split
  · rfl
  · exact (hr _ ‹_› _ _).symm

theorem restrict_comp (sub : K ⊆ J) (r : Entry x.size T) :
    restrict K (restrict J r) = restrict K r := by
  funext j
  by_cases h : j.1.1 ∈ x.kept K
  · simp [restrict,mask,h,x.kept_mono sub h]
  simp [restrict,mask,h]

/-- Exactly the residual prefix budget matters when changing allocations.
The target capacity may be smaller or larger than the original one. -/
theorem restrict_visible_iff {r : Entry x.size (steps U)} (hr : r ∈ visible x s b U J) :
    restrict K r ∈ visible x s' b' U K ↔ Fits (walks s' b') (picks s' b') (restrict K r) := by
  rw [mem_visible]
  exact ⟨fun h => h.2.1,fun hf => ⟨(mem_visible.mp hr).1.mask _,hf,restrict_confined K r⟩⟩

theorem restrict_visible_same {r : Entry x.size (steps U)} (hr : r ∈ visible x s b U J) :
    restrict K r ∈ visible x s b U K :=
  (restrict_visible_iff hr).mpr ((mem_visible.mp hr).2.1.mask _)

theorem restrict_fits {r : Entry x.size T} (l : Fin x.size → ℕ)
    (hc : ∀ i ∈ x.kept K, ∀ j u, l i ≤ j → r ((i,j),u) = none)
    (hs : (∑ i ∈ x.kept K, l i) ≤ R)
    (hv : ((x.kept K).filter (fun i => 0 < l i)).card ≤ v) :
    Fits R v (restrict K r) := by
  let L (i) := if i ∈ x.kept K then l i else 0
  refine ⟨L,Budget.mem_sparseShapes.mpr ⟨?_,?_⟩,?_⟩
  · simpa only [L,← sum_filter,filter_mem_eq_inter,univ_inter] using hs
  · apply (card_le_card _).trans hv
    intro i hi
    have hu := (mem_filter.mp hi).2
    by_cases h : i ∈ x.kept K
    · exact mem_filter.mpr ⟨h,by simpa [L,h] using hu⟩
    simp [L,h] at hu
  intro i j u hj
  by_cases hi : i ∈ x.kept K
  · simpa [restrict,mask,hi] using hc i hi j u (by simpa [L,hi] using hj)
  simp [restrict,mask,hi]

theorem restrict_visible {r : Entry x.size (steps U)} (hr : r ∈ visible x s b U J)
    (l : Fin x.size → ℕ) (hc : ∀ i ∈ x.kept K, ∀ j u, l i ≤ j → r ((i,j),u) = none)
    (hs : (∑ i ∈ x.kept K, l i) ≤ walks s' b')
    (hv : ((x.kept K).filter (fun i => 0 < l i)).card ≤ picks s' b') :
    restrict K r ∈ visible x s' b' U K :=
  (restrict_visible_iff hr).mpr (restrict_fits l hc hs hv)

/-- A finite record in the new budget represents exactly the desired
restriction, even if the old and new numbers of walk slots differ. -/
theorem transfer {m a : ℕ} (F : Scale x m a b' s') (hk : K.card ≤ s')
    {r : Budget.Entry x.size (walks s b) (steps U)} (hr : r ∈ Band.visible x s b U J)
    (l : Fin x.size → ℕ)
    (hc : ∀ i ∈ x.kept K, ∀ j : Fin (walks s b), ∀ u, l i ≤ j.val → r ((i,j),u) = none)
    (hs : (∑ i ∈ x.kept K, l i) ≤ walks s' b') :
    let q := restrict K (extend r)
    trim (walks s' b') q ∈ Band.visible x s' b' U K ∧ extend (trim (walks s' b') q) = q := by
  intro q
  have he : q ∈ visible x s' b' U K := by
    refine restrict_visible (extend_visible_iff.mpr hr) l ?_ hs
      ((card_filter_le _ _).trans (x.kept_bound K F.height hk F.pos F.enough))
    intro i hi j u hj
    unfold extend
    split
    · exact hc i hi _ u hj
    rfl
  exact ⟨trim_visible he,(mem_visible.mp he).2.1.extend_trim⟩

end
end IntervalSums.Comparison.Pivot.Band.Stable
