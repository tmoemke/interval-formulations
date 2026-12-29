/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandTable
public import IntervalSums.BandRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Realizing the local equations by deterministic assignments

Each sample fixes coherent descriptors and a response to each possible
probe. The row for a descriptor and a probe record is the event that
both agree with the sample. Taking one sample with unit mass gives
integral rows. Any finite nonnegative mixture works with the same
refinement and deletion equations.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
noncomputable section

/-- Only subsets inside the budget require realized descriptors. -/
structure Honest (Ω : Type) (x : Requests) (s : ℕ)
    (D : Finset (Fin x.size) → Type) where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  forget : ∀ {K J}, K ⊆ J → D J → D K
  desc : Ω → ∀ K, K.card ≤ s → D K
  coherent : ∀ ω {K J} (sub : K ⊆ J) (hj : J.card ≤ s),
    forget sub (desc ω J hj) = desc ω K ((card_le_card sub).trans hj)

namespace Honest

variable {Ω : Type} {x : Requests} {D : Finset (Fin x.size) → Type}
    {s b d U n : ℕ} {hU : 0 < U} (H : Honest Ω x s D)

def holds (K) (u : D K) (ω : Ω) : Prop := ∃ hk, H.desc ω K hk = u

theorem holds_iff {K : Finset (Fin x.size)} (hk : K.card ≤ s) (u : D K) (ω : Ω) :
    H.holds K u ω ↔ H.desc ω K hk = u :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨hk,h⟩⟩

variable [Fintype Ω]

/-- Every sample selects exactly one answer to each allowed refinement. -/
def table : Table (Ω → Prop) where
  mass E := ∑ ω, if E ω then H.mass ω else 0
  nonneg E := sum_nonneg fun ω _ => by split <;> [exact H.nonneg ω; exact le_rfl]
  legal E := fun {A} next => ∀ ω, ∃ a : A, ∀ v, next v ω ↔ E ω ∧ v = a
  marginal E _ _ next h := by
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    obtain ⟨a,ha⟩ := h ω
    by_cases he : E ω <;> simp [ha,he]

theorem zero : H.table.mass (fun _ => False) = 0 := by simp [table]

theorem witness {E : Ω → Prop} (hp : 0 < H.table.mass E) : ∃ ω, E ω := by
  by_contra! hn
  simp [table,hn] at hp

variable {I Q A : Type}

/-- Entries of a record that were never requested impose no restriction. -/
def accepts (f : Ω → I → Q → A) (E : Ω → Prop) (r : Record I Q A) (ω : Ω) : Prop :=
  E ω ∧ ∀ i q a, r i = some (q,a) → a = f ω i q

theorem allows [DecidableEq I] (f : Ω → I → Q → A) (E : Ω → Prop)
    (S : Finset (Record I Q A)) : Allows H.table (accepts f E) S := by
  intro r _ i hi q _ ω
  refine ⟨f ω i q,?_⟩
  intro a
  constructor
  · rintro ⟨he,h⟩
    refine ⟨⟨he,?_⟩,h i q a (by simp)⟩
    intro j p v hv
    have hji : j ≠ i := by rintro rfl; simp [hi] at hv
    exact h j p v (by rwa [Function.update_of_ne hji])
  rintro ⟨⟨he,h⟩,rfl⟩
  refine ⟨he,?_⟩
  intro j p v hv
  by_cases hji : j = i
  · subst j
    simp at hv
    rw [← hv.2,hv.1]
  exact h j p v (by rwa [Function.update_of_ne hji] at hv)

variable [∀ K, Fintype (D K)]

abbrev Responses (Ω : Type) (x : Requests) (s b U : ℕ) :=
  Ω → Budget.Name x.size (walks s b) × Slot (steps U) → Oracle (steps U)

/-- Refinement holds at every unanswered slot. Deletion holds for every
record because the answers are fixed independently of the descriptor view. -/
def rows (b U : ℕ) (f : Responses Ω x s b U) : Rows (Ω → Prop) x s b U D where
  W := H.table
  zero _ := False
  hz := H.zero
  forget := H.forget
  entry K u := accepts f (H.holds K u)
  legal K _ u := H.allows f (H.holds K u) _
  drop {K J} sub hj u r _ _ := by
    have hk := (card_le_card sub).trans hj
    change (∑ v with H.forget sub v = u, ∑ ω,
      if accepts f (H.holds J v) r ω then H.mass ω else 0) = _
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_filter,sum_eq_single (H.desc ω J hj)]
    · by_cases he : H.desc ω K hk = u <;>
        simp only [H.coherent ω sub hj,accepts,H.holds_iff hj,H.holds_iff hk,
          he,if_true,if_false,true_and,false_and]
    · intro v _ hv
      simp only [accepts,H.holds_iff hj,Ne.symm hv,false_and,if_false,ite_self]
    · simp

omit [Fintype Ω] in
theorem accepts_blank (f : Ω → I → Q → A) (E : Ω → Prop) : accepts f E (blank _ _ _) = E := by
  funext ω
  simp [accepts,blank]

theorem rows_blank (f : Responses Ω x s b U) (K) (u : D K) :
    (H.rows b U f).entry K u (blank _ _ _) = H.holds K u :=
  accepts_blank _ _

theorem rows_total (f : Responses Ω x s b U) {K : Finset (Fin x.size)} (hk : K.card ≤ s) :
    (∑ u, (H.rows b U f).W.mass ((H.rows b U f).entry K u (blank _ _ _))) = ∑ ω, H.mass ω := by
  simp_rw [H.rows_blank]
  change (∑ u, ∑ ω, if H.holds K u ω then H.mass ω else 0) = _
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => by simp [H.holds_iff hk]

/-- At each pivot every slot reads the oracle of the same raw number. -/
def responses (x : Requests) (s b : ℕ) (t : Seed U hU) (y : Ω → Fin x.size → Number d) :
    Responses Ω x s b U := fun ω i => truthful t (y ω i.1.1)

def truthfulRows (b : ℕ) (t : Seed U hU) (y : Ω → Fin x.size → Number d) :=
  H.rows b U (responses x s b t y)

/-- One integral assignment, including the case of empty descriptor
types outside the budget. -/
def point (forget : ∀ {K J}, K ⊆ J → D J → D K)
    (u : ∀ K : Finset (Fin x.size), K.card ≤ s → D K)
    (hc : ∀ {K J} (sub : K ⊆ J) (hj : J.card ≤ s),
      forget sub (u J hj) = u K ((card_le_card sub).trans hj)) : Honest Unit x s D where
  mass _ := 1
  nonneg _ := zero_le_one
  forget := forget
  desc _ := u
  coherent _ := hc

theorem integral (H : Honest Unit x s D) (h : H.mass () = 1) (f : Responses Unit x s b U)
    (K) (u : D K) (r) : (H.rows b U f).W.mass ((H.rows b U f).entry K u r) =
      if accepts f (H.holds K u) r () then 1 else 0 := by
  change (∑ ω : Unit, if accepts f (H.holds K u) r ω then H.mass ω else 0) = _
  rw [Fintype.sum_unique]
  exact congrArg (fun z => if accepts f (H.holds K u) r () then z else 0) h

variable (b : ℕ) (t : Seed U hU) (y : Ω → Fin x.size → Number d)
    {K : Finset (Fin x.size)} (u : D K) (e : Fin n ↪ Fin x.size)
    (ho : ∀ ω, H.holds K u ω → ∀ i j, x.leftOf (e i) (e j) → y ω (e i) ≤ y ω (e j))

/-- The same event table also provides the one- and two-pivot entries.
The order condition concerns only samples with the given descriptor. -/
def group : GroupRaw (Ω → Prop) x s b d t e where
  W := H.table
  zero _ := False
  hz := H.zero
  single i v := accepts (responses x s b t y) (fun ω => H.holds K u ω ∧ y ω (e i) = v)
  pair i j v w := accepts (responses x s b t y)
    (fun ω => H.holds K u ω ∧ y ω (e i) = v ∧ y ω (e j) = w)
  legal _ _ := H.allows _ _ _
  law i j _ := by
    constructor
    · intro v r _
      apply H.table.marginal
      intro ω
      refine ⟨y ω (e j),fun w => ?_⟩
      exact ⟨fun ⟨⟨he,hv,hw⟩,ha⟩ => ⟨⟨⟨he,hv⟩,ha⟩,hw.symm⟩,
        fun ⟨⟨⟨he,hv⟩,ha⟩,hw⟩ => ⟨⟨he,hv,hw.symm⟩,ha⟩⟩
    intro w r _
    apply H.table.marginal
    intro ω
    refine ⟨y ω (e i),fun v => ?_⟩
    exact ⟨fun ⟨⟨he,hv,hw⟩,ha⟩ => ⟨⟨⟨he,hw⟩,ha⟩,hv.symm⟩,
      fun ⟨⟨⟨he,hw⟩,ha⟩,hv⟩ => ⟨⟨he,hv.symm,hw⟩,ha⟩⟩
  order i j hij v w r _ hp := by
    obtain ⟨ω,⟨he,hv,hw⟩,_⟩ := H.witness hp
    rw [← hv,← hw]
    exact ho ω he i j hij
  agrees i v r _ hp l j q a ha := by
    obtain ⟨ω,⟨_,hv⟩,hf⟩ := H.witness hp
    rw [← hv]
    exact hf ((e i,l),j) q a ha

theorem single_sum (i : Fin n) (r) :
    (∑ v, H.table.mass ((H.group b t y u e ho).single i v r)) =
      H.table.mass ((H.truthfulRows b t y).entry K u r) := by
  apply H.table.marginal
  intro ω
  refine ⟨y ω (e i),fun v => ?_⟩
  exact ⟨fun ⟨⟨he,hv⟩,ha⟩ => ⟨⟨he,ha⟩,hv.symm⟩,
    fun ⟨⟨he,ha⟩,hv⟩ => ⟨⟨he,hv.symm⟩,ha⟩⟩

def rawMass (i : Fin n) (v : Number d) :=
  H.table.mass (fun ω => H.holds K u ω ∧ y ω (e i) = v)

omit [∀ K, Fintype (D K)] in
theorem common : Common (fun t : Seed U hU => H.group b t y u e ho) (H.rawMass y u e) := by
  intro t i v
  exact congrArg H.table.mass (accepts_blank _ _)

omit [∀ K, Fintype (D K)] in
theorem rawMass_total (i : Fin n) : ∑ v, H.rawMass y u e i v = H.table.mass (H.holds K u) := by
  apply H.table.marginal
  intro ω
  refine ⟨y ω (e i),fun v => ?_⟩
  exact and_congr_right fun _ => eq_comm

end Honest
end
end IntervalSums.Comparison.Pivot.Band
