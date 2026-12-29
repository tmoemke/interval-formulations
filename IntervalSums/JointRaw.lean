/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RawExperiment
public import IntervalSums.FlowObserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bounded raw panels

A panel stores one assignment on a request of at most `b` keys. All
larger requests share a single invalid entry. The local equations use
only one-key deletions and forbidden pair entries. They imply all the
marginals and support conditions needed by the raw experiment.
-/
namespace IntervalSums.Labels.Multi
open Finset Classical Experiment
noncomputable section

def Panel (Q A : Type) (b : ℕ) :=
  Option (Σ K : {K : Finset Q // K.card ≤ b}, ↥K.val → A)

namespace Panel
variable {Q A : Type} {b : ℕ}

instance [Fintype Q] [Fintype A] : Fintype (Panel Q A b) := by
  unfold Panel
  infer_instance

def invalid : Panel Q A b := none

def allows (b : ℕ) (K : Finset Q) := K.card ≤ b

def encode (b : ℕ) (K : Finset Q) (z : K → A) : Panel Q A b :=
  if hk : K.card ≤ b then some ⟨⟨K,hk⟩,z⟩ else invalid

theorem encode_invalid {K : Finset Q} (h : b < K.card) (z : K → A) :
    encode b K z = invalid := dif_neg (not_le_of_gt h)

theorem encode_injective {K : Finset Q} (h : K.card ≤ b) :
    Function.Injective (encode (A := A) b K) := by
  intro z y e
  simp [encode,h] at e
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj e)).2

/-- Order a request by its fixed finite enumeration, then pad with empty slots. -/
def slots (b : ℕ) (K : Finset Q) (z : K → A) (i : Fin b) : Option (Q × A) :=
  if h : i.val < Fintype.card K then
    let j := (Fintype.equivFin K).symm ⟨i.val,h⟩
    some (j.val,z j)
  else none

theorem mem_slots {K : Finset Q} (hk : K.card ≤ b) (z : K → A) (q : Q) (a : A) :
    (∃ i : Fin b, slots b K z i = some (q,a)) ↔ ∃ hq : q ∈ K, z ⟨q,hq⟩ = a := by
  constructor
  · rintro ⟨i,hi⟩
    unfold slots at hi
    split at hi
    · rename_i h
      let j := (Fintype.equivFin K).symm ⟨i.val,h⟩
      have h₁ : j.val = q := congrArg Prod.fst (Option.some.inj hi)
      have h₂ : z j = a := congrArg Prod.snd (Option.some.inj hi)
      subst q
      exact ⟨j.property,h₂⟩
    contradiction
  · rintro ⟨hq,rfl⟩
    let j : K := ⟨q,hq⟩
    let k := Fintype.equivFin K j
    have hc : Fintype.card K ≤ b := by simpa using hk
    refine ⟨⟨k.val,k.isLt.trans_le hc⟩,?_⟩
    simp only [slots,dif_pos k.isLt]
    simp [k,j]

/-- The outer option distinguishes the invalid code from the empty request. -/
def pack (u : Panel Q A b) : Option (Fin b → Option (Q × A)) :=
  Option.map (fun v => slots b v.1.val v.2) u

theorem pack_injective : Function.Injective (pack (Q := Q) (A := A) (b := b)) := by
  intro x y he
  unfold Panel at x y
  rcases x with _ | ⟨⟨K,hK⟩,f⟩ <;> rcases y with _ | ⟨⟨J,hJ⟩,g⟩
  · rfl
  · contradiction
  · contradiction
  have e : slots b K f = slots b J g := Option.some.inj he
  have eq (q : Q) (a : A) : (∃ hq : q ∈ K, f ⟨q,hq⟩ = a) ↔
      ∃ hq : q ∈ J, g ⟨q,hq⟩ = a := by
    rw [← mem_slots hK,← mem_slots hJ,e]
  have h : K = J := by
    ext q
    constructor
    · intro hq
      exact ((eq q (f ⟨q,hq⟩)).mp ⟨hq,rfl⟩).choose
    · intro hq
      exact ((eq q (g ⟨q,hq⟩)).mpr ⟨hq,rfl⟩).choose
  subst J
  have hfg : f = g := by
    funext i
    exact ((eq i.val (f i)).mp ⟨i.property,rfl⟩).choose_spec.symm
  subst g
  rfl

theorem card_le [Fintype Q] [Fintype A] (b : ℕ) :
    Fintype.card (Panel Q A b) ≤ (Fintype.card Q * Fintype.card A + 1)^b + 1 := by
  refine (Fintype.card_le_of_injective pack pack_injective).trans ?_
  simp

variable [Fintype A]

structure Identities (ord : Q → Q → Prop) (read : Q → A → ℝ) (w : Panel Q A b → ℝ) : Prop where
  zero : w invalid = 0
  delete : ∀ J : Finset Q, J.card ≤ b → ∀ p ∈ J, ∀ y : J.erase p → A,
    (∑ z with rawRestrict (erase_subset p J) z = y, w (encode b J z)) =
      w (encode b (J.erase p) y)
  forbidden : ∀ p r, ord p r → ({p,r} : Finset Q).card ≤ b →
    ∀ z : ({p,r} : Finset Q) → A,
      read r (z ⟨r,by simp⟩) < read p (z ⟨p,by simp⟩) → w (encode b {p,r} z) = 0

structure Legal (ord : Q → Q → Prop) (read : Q → A → ℝ) (w : Panel Q A b → ℝ) : Prop
    extends Identities ord read w where
  nonneg : ∀ c, 0 ≤ w c

def space (ord : Q → Q → Prop) (read : Q → A → ℝ) (b : ℕ) :
    Submodule ℝ (Panel Q A b → ℝ) where
  carrier := {w | Identities ord read w}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro v w hv hw
    change Identities ord read v at hv
    change Identities ord read w at hw
    constructor
    · simp [hv.zero,hw.zero]
    · intro J hj p hp y
      simp only [Pi.add_apply,sum_add_distrib,hv.delete J hj p hp y,hw.delete J hj p hp y]
    · intro p r h hb z hz
      simp [hv.forbidden p r h hb z hz,hw.forbidden p r h hb z hz]
  smul_mem' := by
    intro c v hv
    change Identities ord read v at hv
    constructor
    · simp [hv.zero]
    · intro J hj p hp y
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hv.delete J hj p hp y]
    · intro p r h hb z hz
      simp [hv.forbidden p r h hb z hz]

variable {ord : Q → Q → Prop} {read : Q → A → ℝ} {w : Panel Q A b → ℝ}

theorem Legal.test (h : Legal ord read w) {K J : Finset Q} (sub : K ⊆ J)
    (hj : J.card ≤ b) (g : (K → A) → ℝ) :
    ∑ y, w (encode b K y) * g y = ∑ z, w (encode b J z) * g (rawRestrict sub z) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases he : K = J
    · subst J
      rfl
    obtain ⟨p,hp,hs⟩ := ssubset_iff_exists_subset_erase.mp (Finset.ssubset_iff_subset_ne.mpr ⟨sub,he⟩)
    have hL := erase_ssubset hp
    rw [ih _ hL hs ((card_le_card hL.1).trans hj)]
    have hw : (fun y => w (encode b (J.erase p) y)) =
        Flow.push (rawRestrict (erase_subset p J)) (fun z => w (encode b J z)) :=
      funext fun y => (h.delete J hj p hp y).symm
    exact (congrArg (fun v : (J.erase p → A) → ℝ =>
      ∑ y, v y * g (rawRestrict hs y)) hw).trans
      (Flow.push_test _ _ (fun y => g (rawRestrict hs y)))

theorem Legal.marginals (h : Legal ord read w) :
    RawMarginals (allows b) (encode b) w := by
  intro K J sub _ hj y
  have e := h.test sub hj (fun v => if v = y then 1 else 0)
  simpa [mul_ite,← sum_filter] using e.symm

theorem Legal.pairs (h : Legal ord read w) :
    RawPairs ord (allows b) read (encode b) w := by
  intro p r hp hb z hz
  exact le_of_not_gt fun hlt => hz.ne' (h.forbidden p r hp hb z hlt)

theorem Legal.good (h : Legal ord read w) :
    (raw ord (allows b) read (encode b)).Good w :=
  raw_good _ _ _ _ _ (fun sub hj => (card_le_card sub).trans hj) h.nonneg h.marginals h.pairs

/-- Every allowed request has the mass of the empty request, even when it is zero. -/
theorem Legal.total (h : Legal ord read w) {K : Finset Q} (hk : K.card ≤ b) :
    ∑ y, w (encode b K y) = w (encode b ∅ (fun i => False.elim (notMem_empty _ i.property))) := by
  have hr (z : K → A) : rawRestrict (empty_subset K) z =
      fun i => False.elim (notMem_empty _ i.property) := by
    funext i
    exact (notMem_empty _ i.property).elim
  simpa [hr] using
    h.marginals (empty_subset K) (by simp [allows]) hk
      (fun i => False.elim (notMem_empty _ i.property))

/-- Assign unit mass precisely to the restrictions of one truthful marking. -/
def truth (b : ℕ) (v : Q → A) (c : Panel Q A b) : ℝ :=
  match c with
  | none => 0
  | some u => if u.2 = fun i => v i.val then 1 else 0

omit [Fintype A] in
theorem truth_encode (v : Q → A) {K : Finset Q} (hk : K.card ≤ b) (z : K → A) :
    truth b v (encode b K z) = if z = fun i => v i.val then 1 else 0 := by
  simp only [encode,dif_pos hk,truth]

theorem truth_test (v : Q → A) {K : Finset Q} (hk : K.card ≤ b) (g : (K → A) → ℝ) :
    ∑ z, truth b v (encode b K z) * g z = g (fun i => v i.val) := by
  simp [truth_encode v hk,ite_mul]

theorem truth_mean (v : Q → A) {K : Finset Q} (hk : K.card ≤ b) (f : (Q → ℝ) → ℝ)
    (hf : ∀ x y, (∀ p ∈ K, x p = y p) → f x = f y) :
    (raw ord (allows b) read (encode b)).mean (truth b v) K f =
      f (fun p => read p (v p)) := by
  simp only [mean,raw,mul_one]
  refine (truth_test v hk (fun z => f (rawValue read K z))).trans (hf _ _ ?_)
  intro p hp
  simp only [rawValue,dif_pos hp]

theorem truth_legal (b : ℕ) (v : Q → A) (ho : ∀ p r, ord p r → read p (v p) ≤ read r (v r)) :
    Legal ord read (truth b v) where
  nonneg := by
    intro c
    unfold Panel at c
    cases c <;> simp only [truth]
    · exact le_rfl
    split <;> norm_num
  zero := rfl
  delete := by
    intro J hj p hp y
    have hk := (card_le_card (erase_subset p J)).trans hj
    simp_rw [truth_encode v hj,truth_encode v hk]
    rw [sum_filter,sum_eq_single (fun i : J => v i.val)]
    · have he : rawRestrict (erase_subset p J) (fun i : J => v i.val) =
          fun i => v i.val := rfl
      simp [he,eq_comm]
    · intro z _ hne
      simp [hne]
    · simp
  forbidden := by
    intro p r hp hb z hlt
    rw [truth_encode v hb]
    apply if_neg
    intro he
    subst z
    exact (not_lt_of_ge (ho p r hp)) hlt

end Panel
end
end IntervalSums.Labels.Multi
