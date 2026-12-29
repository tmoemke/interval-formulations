/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapListing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Reachable stores without enumerating malformed bit strings

The kth list contains the vertices discovered up to depth k. Duplicate
removal bounds every intermediate list, independently of the number of
paths. Only the original number of states is needed as an iteration bound. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine Enumerate

variable {S R A : Type} {n : ℕ} {G : Grammar S R A}

structure Book (L : Layout G n) (P : Config n) where
  ss : Input S
  tt : Input R
  initial : List S
  nodup : initial.Nodup
  root : ∀ s, s ∈ initial ↔ G.root s
  sk : S → Tape
  rk : R → Tape
  ak : A → Tape
  si : Function.Injective sk
  ri : Function.Injective rk
  ai : Function.Injective ak
  value : R → Tape

namespace Book
open scoped Classical
noncomputable section
variable {L : Layout G n} {P : Config n} (B : Book L P)

def seed := B.initial.map fun s => (s,empty P)

def fire (x : (S × Store P) × R) : Option (L.Rule P) :=
  if h : x.1.1 = G.src x.2 ∧ L.Allowed P (x.2,x.1.2) then some ⟨_,h.2⟩ else none

def arcs (xs : List (S × Store P)) :=
  ((xs.product B.tt.data).filterMap (fire (L := L))).dedup

theorem mem_arcs (xs : List (S × Store P)) (t : L.Rule P) :
    t ∈ B.arcs xs ↔ (L.expand P).src t ∈ xs := by
  rw [arcs,List.mem_dedup,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨s,w⟩,r⟩,hm,e⟩
    unfold fire at e
    split at e
    next h =>
      cases e
      have := (List.mem_product.mp hm).1
      rw [show s = G.src r from h.1] at this
      exact this
    contradiction
  · intro hm
    refine ⟨((L.expand P).src t,t.val.1),List.mem_product.mpr ⟨hm,B.tt.complete _⟩,?_⟩
    rw [fire,dif_pos ⟨rfl,t.property⟩]
    rfl

def sons (t : L.Rule P) := ((L.expand P).parts t).filterMap Sum.getLeft?

theorem mem_sons {t : L.Rule P} {x : S × Store P} :
    x ∈ sons t ↔ Sum.inl x ∈ (L.expand P).parts t := by
  rw [sons,List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,e⟩
    cases p with
    | inl s => cases e; exact hp
    | inr _ => contradiction
  · exact fun h => ⟨.inl x,h,rfl⟩

def step (xs : List (S × Store P)) := (xs ++ (B.arcs xs).flatMap sons).dedup

def frontier : ℕ → List (S × Store P)
  | 0 => B.seed
  | k+1 => B.step (frontier k)

theorem seed_iff (x : S × Store P) : x ∈ B.seed ↔ (L.expand P).root x := by
  rcases x with ⟨s,w⟩
  simp [seed,Layout.expand,B.root,eq_comm]

theorem seed_nodup : B.seed.Nodup :=
  B.nodup.map (fun _ _ h => congrArg Prod.fst h)

theorem nodup_frontier (k : ℕ) : (B.frontier k).Nodup := by
  cases k
  · exact B.seed_nodup
  · exact List.nodup_dedup _

theorem next_iff (k : ℕ) (x : S × Store P) :
    x ∈ B.frontier (k+1) ↔ x ∈ B.frontier k ∨ ∃ t,
      (L.expand P).src t ∈ B.frontier k ∧ Sum.inl x ∈ (L.expand P).parts t := by
  simp only [frontier,step,List.mem_dedup,List.mem_append,List.mem_flatMap,mem_sons,mem_arcs]

theorem grows {k m : ℕ} (le : k ≤ m) : B.frontier k ⊆ B.frontier m := by
  induction le with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun _ h => (B.next_iff ..).mpr (.inl (ih h))

def rank (s : S) := (B.ss.data.toFinset.filter (fun t => G.height s < G.height t)).card

theorem rank_lt {s t : S} (e : G.height s < G.height t) : B.rank t < B.rank s := by
  apply Finset.card_lt_card
  constructor
  · intro u hu
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨m,e.trans h⟩
  · intro h
    have := h (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (B.ss.complete t),e⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp this).2

theorem rank_le (s : S) : B.rank s ≤ B.ss.data.length :=
  (Finset.card_filter_le ..).trans (List.toFinset_card_le ..)

/-- A state discovered late has already been discovered by its rank. -/
theorem early {k : ℕ} {x : S × Store P} (h : x ∈ B.frontier k) :
    x ∈ B.frontier (B.rank x.1) := by
  induction k generalizing x with
  | zero => exact B.grows (Nat.zero_le _) h
  | succ k ih =>
    rcases (B.next_iff k x).mp h with old|⟨t,m,c⟩
    · exact ih old
    have lt := B.rank_lt ((L.expand P).down _ _ c)
    exact B.grows lt ((B.next_iff _ _).mpr (.inr ⟨t,ih m,c⟩))

def deck : Listing (L.expand P) where
  nodes := B.frontier B.ss.data.length
  roots := B.seed
  arcs := B.arcs (B.frontier B.ss.data.length)
  nodup_nodes := B.nodup_frontier _
  nodup_roots := B.seed_nodup
  nodup_arcs := List.nodup_dedup _
  roots_iff := B.seed_iff
  starts _ h := B.grows (Nat.zero_le _) h
  arcs_iff := B.mem_arcs _
  closed t m s c := B.grows (B.rank_le _) (B.early ((B.next_iff B.ss.data.length s).mpr
    (.inr ⟨t,(B.mem_arcs _ _).mp m,c⟩)))

theorem ready {k : ℕ} {x : S × Store P} (h : x ∈ B.frontier k) :
    ∃ f, L.At P f x.1 x.2 := by
  induction k generalizing x with
  | zero =>
    obtain ⟨s,w⟩ := x
    obtain ⟨m,e⟩ := (B.seed_iff _).mp h
    change w = empty P at e
    subst w
    exact ⟨_,L.root_at P m⟩
  | succ k ih =>
    rcases (B.next_iff k x).mp h with old|⟨t,m,c⟩
    · exact ih old
    obtain ⟨f,r⟩ := ih m
    obtain ⟨mem,e⟩ := Layout.mem_decorate c
    rw [e]
    exact ⟨_,L.child_at P (t := t) r mem⟩

end
end Book
end IntervalSums.Adaptive.Cap
