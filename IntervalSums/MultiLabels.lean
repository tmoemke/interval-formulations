/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotBalance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Labels from several ordered lists

Keys may include source and raw or proxy tags. The relation compares only
the pairs needed within a list. A request may have separate budgets at
each source. Deletion is needed only for admissible requests, and a
single law covering every list at once is unnecessary.
-/
namespace IntervalSums.Labels.Multi
open Finset Flow Classical Comparison.Pivot
noncomputable section

variable {P I : Type} {q : I → ℕ} {ord : P → P → Prop} {allows : Finset P → Prop}

/-- Unnormalized finite laws. A draw needs to respect the specified
relation only between keys in the request. -/
structure Family (ord : P → P → Prop) (allows : Finset P → Prop) where
  μ : Finset P → Law (P → ℝ)
  consistent : ∀ {K J : Finset P}, K ⊆ J → allows K → allows J → ∀ f : (P → ℝ) → ℝ,
    (∀ x y, (∀ p ∈ K, x p = y p) → f x = f y) → (μ K).avg f = (μ J).avg f
  ordered : ∀ K, allows K → (μ K).Supports
    (fun y => ∀ p ∈ K, ∀ r ∈ K, ord p r → y p ≤ y r)

structure Thresholds (ord : P → P → Prop) (q : I → ℕ) where
  positive : ∀ i, 0 < q i
  key : ∀ i, ∀ j : ℕ, 0 < j → j < q i → P
  ordered : ∀ i j (hj : 0 < j) (hu : j+1 < q i),
    ord (key i j hj (Nat.lt_of_succ_lt hu)) (key i (j+1) (Nat.succ_pos _) hu)
  cut : I → ℝ

namespace Thresholds
variable (T : Thresholds ord q)

def read (i : I) (j : Fin (q i+1)) :=
  if h : 0 < j.val ∧ j.val < q i then some (T.key i j.val h.1 h.2) else none

def value (i : I) (j : Fin (q i+1)) (y : P → ℝ) : ℝ :=
  if j.val = 0 then 1 else
    match T.read i j with
    | none => 0
    | some p => if y p ≤ T.cut i then 1 else 0

def tests : TestSystem P ℝ q where
  key := T.read
  value := T.value
  depends := by
    intro i j y z he
    unfold value
    cases h : T.read i j with
    | none => rfl
    | some p => simp only [he p h]

theorem next {K : Finset P} (i : I) (j : Fin (q i)) (y : P → ℝ)
    (ha : T.tests.stored K i j.castSucc) (hb : T.tests.stored K i j.succ)
    (hy : ∀ p ∈ K, ∀ r ∈ K, ord p r → y p ≤ y r) :
    T.value i j.succ y ≤ T.value i j.castSucc y := by
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · simp [value,h0,read]
    split_ifs <;> simp
    split <;> simp
  by_cases h1 : j.val+1 < q i
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
    have hu := ha (T.key i j.val hpos hj) (by simp [tests,read,hpos,hj])
    have hv := hb (T.key i (j.val+1) (Nat.succ_pos _) h1) (by simp [tests,read,h1])
    have he := hy _ hu _ hv (T.ordered i j.val hpos h1)
    simp only [value,read,Fin.val_succ,Fin.val_castSucc,if_neg h0,if_neg (Nat.succ_ne_zero _),
      dif_pos (And.intro hpos hj),dif_pos (And.intro (Nat.succ_pos _) h1)]
    split
    · rename_i h
      rw [if_pos (he.trans h)]
    split <;> simp
  simp [value,read,h1,h0,hj,Nat.pos_of_ne_zero h0]
  split <;> simp

end Thresholds

variable [Fintype I] (T : Thresholds ord q) (M : Family ord allows)

/-- Every subset of a neighboring pair of cuts in each slot is allowed.
No global downward closure or uniform size bound is required. -/
def Fits (T : Thresholds ord q) (allows : Finset P → Prop) : Prop :=
  ∀ y : Label q, ∀ K, K ⊆ T.tests.neighbors y → allows K

/-- At one cut, even repeated keys can be charged to their reading slots. -/
theorem keys_charge (R : P → Prop) [DecidablePred R] (slots : Finset I)
    (hit : ∀ i j hj hu, R (T.key i j hj hu) → i ∈ slots) (a : Cut q) :
    ((T.tests.keys a).filter R).card ≤ slots.card := by
  let reads := slots.image fun i => T.tests.key i (a i)
  refine (card_le_card (t := eraseNone reads) ?_).trans
    ((card_eraseNone_le _).trans card_image_le)
  intro p hp
  obtain ⟨hm,hr⟩ := mem_filter.mp hp
  obtain ⟨i,hi⟩ := T.tests.mem_keys.mp hm
  refine mem_eraseNone.mpr (mem_image.mpr ⟨i,?_,hi⟩)
  simp only [Thresholds.tests,Thresholds.read] at hi
  split at hi
  · exact hit i _ _ _ ((Option.some.inj hi).symm ▸ hr)
  · contradiction

/-- Each source may have a different budget, and a key may count towards
several of them. No bound on the number of sources is needed. -/
theorem fits_of_budgets {A : Type} (R : A → P → Prop) [∀ u, DecidablePred (R u)]
    (slots : A → Finset I) (cap : A → ℕ)
    (hit : ∀ u i j hj hu, R u (T.key i j hj hu) → i ∈ slots u)
    (bound : ∀ u, 2 * (slots u).card ≤ cap u) :
    Fits T (fun K => ∀ u, (K.filter (R u)).card ≤ cap u) := by
  intro y K hk u
  refine (card_le_card (filter_subset_filter (R u) hk)).trans ?_
  rw [TestSystem.neighbors,filter_union]
  have hb := keys_charge T (R u) (slots u) (hit u)
  refine (card_union_le _ _).trans ((Nat.add_le_add (hb _) (hb _)).trans ?_)
  rw [← two_mul]
  exact bound u

theorem allowed_keys (h : Fits T allows) (a : Cut q) : allows (T.tests.keys a) := by
  let y : Label q := fun i => ⟨min (a i).val (q i - 1),by have := T.positive i; omega⟩
  apply h y
  apply T.tests.subset_neighbors
  intro i
  have := T.positive i
  simp only [Fin.ext_iff,y,Fin.val_castSucc,Fin.val_succ]
  omega

def momentAt (a : Cut q) := (M.μ (T.tests.keys a)).avg fun x => ∏ i, T.tests.value i (a i) x

theorem depends (a : Cut q) (x y : P → ℝ)
    (he : ∀ p ∈ T.tests.keys a, x p = y p) :
    (∏ i, T.tests.value i (a i) x) = ∏ i, T.tests.value i (a i) y :=
  prod_congr rfl fun i _ =>
    T.tests.depends i (a i) x y fun p hp => he p (T.tests.stored_keys a i p hp)

theorem momentAt_eq (a : Cut q) {K : Finset P} (ha : T.tests.keys a ⊆ K)
    (hu : allows (T.tests.keys a)) (hk : allows K) :
    momentAt T M a = (M.μ K).avg fun x => ∏ i, T.tests.value i (a i) x :=
  M.consistent ha hu hk _ (depends T a)

theorem local_of (h : Fits T allows) : Local (momentAt T M) where
  last a i ha := by
    have hz : (M.μ (T.tests.keys a)).avg (fun _ => 0) = 0 := by simp [Law.avg]
    refine Eq.trans ((M.μ (T.tests.keys a)).avg_congr ?_) hz
    intro j _
    apply prod_eq_zero (mem_univ i)
    simp [Thresholds.tests,Thresholds.value,Thresholds.read,ha,(T.positive i).ne']
  corners x := by
    let read (y : P → ℝ) (i : I) (b : Bool) :=
      if b then T.tests.value i (x i).succ y else T.tests.value i (x i).castSucc y
    have hk := h x _ (Subset.refl _)
    refine ⟨(M.μ (T.tests.neighbors x)).map read,?_,?_⟩
    · intro j hj i
      exact T.next i (x i) _
        (fun p hp => mem_union_left _ (T.tests.mem_keys.mpr ⟨i,hp⟩))
        (fun p hp => mem_union_right _ (T.tests.mem_keys.mpr ⟨i,hp⟩))
        (M.ordered _ hk j hj)
    · intro a ha
      have sub := T.tests.subset_neighbors ha
      rw [momentAt_eq T M a sub (h x _ sub) hk,Law.map_avg]
      apply Law.avg_congr
      intro j _
      refine prod_congr rfl fun i _ => ?_
      rcases ha i with he|he <;> simp [he,read,ne_of_gt Fin.castSucc_lt_succ]

theorem at_zero : momentAt T M (fun _ => 0) = (M.μ ∅).avg (fun _ => 1) := by
  have he : T.tests.keys (fun _ => 0) = ∅ := by
    ext p
    simp [TestSystem.mem_keys,Thresholds.tests,Thresholds.read]
  rw [momentAt,he]
  simp [Thresholds.tests,Thresholds.value]

theorem joint (h : Fits T allows) :
    ∃ V : Law (Label q), moments V = momentAt T M ∧
      V.avg (fun _ => 1) = (M.μ ∅).avg (fun _ => 1) := by
  let hl := local_of T M h
  exact ⟨law hl,funext (recover hl),(mass hl).trans (at_zero T M)⟩

variable {S J : Type} [DecidableEq S] [Fintype J] {G : System S J} {i : S}
    (L : J → Family ord allows)

/-- State equations tested only against observables of the requested keys. -/
def Balanced (G : System S J) (i : S) (K : Finset P) : Prop :=
  ∀ f : (P → ℝ) → ℝ, (∀ x y, (∀ p ∈ K, x p = y p) → f x = f y) →
    Conserved G i (fun j => ((L j).μ K).avg f)

theorem moment_balance_of_keys (a : Cut q) (hc : Balanced L G i (T.tests.keys a)) :
    Conserved G i (fun j => momentAt T (L j) a) :=
  hc _ (depends T a)

theorem moment_balance (h : Fits T allows) (hc : ∀ K, allows K → Balanced L G i K)
    (a : Cut q) : Conserved G i (fun j => momentAt T (L j) a) :=
  moment_balance_of_keys T L a (hc _ (allowed_keys T h a))

theorem label_balance (h : Fits T allows) (hc : ∀ K, allows K → Balanced L G i K)
    (y : Label q) : Conserved G i (fun j => atom (momentAt T (L j)) y) :=
  combine (fun a j => momentAt T (L j) a) (fun a => ∏ l, Labels.coeff (y l) (a l))
    (moment_balance T L h hc)

/-- Conservation holds for every observable of the joint labels, for
any choice of representing laws with the prescribed moments. -/
theorem avg_balance (h : Fits T allows) (hc : ∀ K, allows K → Balanced L G i K)
    (V : J → Law (Label q)) (hm : ∀ j, moments (V j) = momentAt T (L j))
    (f : Label q → ℝ) : Conserved G i (fun j => (V j).avg f) := by
  have hb := combine (fun y j => atom (momentAt T (L j)) y) f (label_balance T L h hc)
  refine Eq.mpr (congrArg (Conserved G i) ?_) hb
  funext j
  rw [← inversion (V j),hm j]

end
end IntervalSums.Labels.Multi
