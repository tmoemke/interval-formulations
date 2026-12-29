/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LabelLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From sparse position requests to a joint law of labels

Each cut of each slot tests at most one position. A tail uses one cut
per slot, while the two neighboring cuts of each proposed label suffice
to certify all its corners at once. The laws on positions are required
to agree only under restriction. Their values outside the requested
positions are arbitrary.
-/
namespace IntervalSums.Labels
open Finset Flow Classical
noncomputable section

/-- Only sets of cardinality at most `s` are used. The laws may have
arbitrary total mass, including zero. -/
structure SparseLaw (P X : Type) (s : ℕ) where
  μ : Finset P → Law (P → X)
  consistent : ∀ {K J : Finset P}, K ⊆ J → J.card ≤ s → ∀ f : (P → X) → ℝ,
    (∀ x y, (∀ p ∈ K, x p = y p) → f x = f y) → (μ K).avg f = (μ J).avg f

variable {P X I : Type} {s : ℕ} {q : I → ℕ}

/-- A missing key denotes a constant test. Binary tests are the main
application, but monotonicity and the endpoints suffice. -/
structure TestSystem (P X : Type) (q : I → ℕ) where
  key : ∀ i, Fin (q i + 1) → Option P
  value : ∀ i, Fin (q i + 1) → (P → X) → ℝ
  depends : ∀ i a x y, (∀ p, key i a = some p → x p = y p) → value i a x = value i a y

namespace TestSystem
variable (T : TestSystem P X q) (M : SparseLaw P X s)

def stored (K : Finset P) (i : I) (a : Fin (q i + 1)) :=
  ∀ p, T.key i a = some p → p ∈ K

/-- No ordering is required for unread positions in a draw. -/
structure Valid : Prop where
  first : ∀ K, K.card ≤ s → (M.μ K).Supports
    (fun x => ∀ i, T.stored K i 0 → T.value i 0 x = 1)
  last : ∀ K, K.card ≤ s → (M.μ K).Supports
    (fun x => ∀ i a, T.stored K i a → a.val = q i → T.value i a x = 0)
  next : ∀ K, K.card ≤ s → (M.μ K).Supports
    (fun x => ∀ i (a : Fin (q i)), T.stored K i a.castSucc → T.stored K i a.succ →
      T.value i a.succ x ≤ T.value i a.castSucc x)

variable [Fintype I]

def keys (a : Cut q) : Finset P :=
  eraseNone (univ.image fun i => T.key i (a i))

theorem mem_keys {a : Cut q} {p : P} :
    p ∈ T.keys a ↔ ∃ i, T.key i (a i) = some p := by simp [keys]

theorem keys_card (a : Cut q) : (T.keys a).card ≤ Fintype.card I :=
  (card_eraseNone_le _).trans (card_image_le.trans (card_univ.le))

theorem stored_keys (a : Cut q) (i : I) : T.stored (T.keys a) i (a i) :=
  fun _ hp => T.mem_keys.mpr ⟨i,hp⟩

def joint (a : Cut q) := (M.μ (T.keys a)).avg fun x => ∏ i, T.value i (a i) x

theorem joint_eq (a : Cut q) {K : Finset P} (ha : T.keys a ⊆ K) (hk : K.card ≤ s) :
    T.joint M a = (M.μ K).avg fun x => ∏ i, T.value i (a i) x := by
  apply M.consistent ha hk
  intro x y he
  exact prod_congr rfl fun i _ => T.depends i (a i) x y fun p hp => he p (T.stored_keys a i p hp)

def neighbors (x : Label q) :=
  T.keys (fun i => (x i).castSucc) ∪ T.keys (fun i => (x i).succ)

theorem neighbors_card (x : Label q) : (T.neighbors x).card ≤ 2 * Fintype.card I := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (T.keys_card _) (T.keys_card _))

theorem subset_neighbors {x : Label q} {a : Cut q}
    (ha : ∀ i, a i = (x i).castSucc ∨ a i = (x i).succ) : T.keys a ⊆ T.neighbors x := by
  intro p hp
  obtain ⟨i,hi⟩ := T.mem_keys.mp hp
  rcases ha i with he|he
  · exact mem_union_left _ (T.mem_keys.mpr ⟨i,by rw [he] at hi; exact hi⟩)
  · exact mem_union_right _ (T.mem_keys.mpr ⟨i,by rw [he] at hi; exact hi⟩)

variable {M}

theorem local_of (h : T.Valid M) (hcap : 2 * Fintype.card I ≤ s) :
    Local (T.joint M) where
  last a i ha := by
    have hk : (T.keys a).card ≤ s := (T.keys_card a).trans (by omega)
    have hz : (M.μ (T.keys a)).avg (fun _ => 0) = 0 := by simp [Law.avg]
    refine Eq.trans ((M.μ (T.keys a)).avg_congr ?_) hz
    intro j hj
    exact prod_eq_zero (mem_univ i) (h.last _ hk j hj i _ (T.stored_keys a i) ha)
  corners x := by
    let read (y : P → X) (i : I) (b : Bool) :=
      if b then T.value i (x i).succ y else T.value i (x i).castSucc y
    have hk := (T.neighbors_card x).trans hcap
    refine ⟨(M.μ (T.neighbors x)).map read,?_,?_⟩
    · intro j hj i
      exact h.next _ hk j hj i (x i)
        (fun p hp => mem_union_left _ (T.mem_keys.mpr ⟨i,hp⟩))
        (fun p hp => mem_union_right _ (T.mem_keys.mpr ⟨i,hp⟩))
    · intro a ha
      rw [T.joint_eq M a (T.subset_neighbors ha) hk,Law.map_avg]
      apply Law.avg_congr
      intro j _
      refine prod_congr rfl fun i _ => ?_
      rcases ha i with he|he <;> simp [he,read,ne_of_gt Fin.castSucc_lt_succ]

theorem at_zero (h : T.Valid M) (hcap : Fintype.card I ≤ s) :
    T.joint M (fun _ => 0) = (M.μ ∅).avg (fun _ => 1) := by
  have hk := (T.keys_card (fun _ => 0)).trans hcap
  rw [M.consistent (empty_subset _) hk (fun _ => 1) (by intros; rfl)]
  apply Law.avg_congr
  intro j hj
  exact prod_eq_one fun i _ => h.first _ hk j hj i (T.stored_keys _ i)

theorem realize (h : T.Valid M) (hcap : 2 * Fintype.card I ≤ s) :
    ∃ L : Law (Label q), moments L = T.joint M ∧
      L.avg (fun _ => 1) = (M.μ ∅).avg (fun _ => 1) := by
  let hl := T.local_of h hcap
  exact ⟨law hl,funext (recover hl),(mass hl).trans (T.at_zero h (by omega))⟩

end TestSystem
end
end IntervalSums.Labels
