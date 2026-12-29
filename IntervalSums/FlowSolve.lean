/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Flow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Maximizing an additive objective on an acyclic transition system

The input list enumerates the permitted tuples in arbitrary order. A merge
sort by source height puts each required child strictly later in the list.
The structurally recursive scan evaluates the tail first, so it computes
each offer once. A table update retains the previous entries at all other
states, including those many levels below the current one. The solver
also tracks the best accepted root seen so far.

The score type can for instance be the integers or the rationals. A tuple
can carry any auxiliary data. No equality test on tuples, trees or scores
is needed beyond the comparison of candidate values.
-/
namespace IntervalSums.Flow
variable {S T R : Type}

def Tree.score [Add R] (f : T → R) : Tree T → R
  | .leaf t => f t
  | .unary t x => f t + x.score f
  | .split t x y => f t + (x.score f + y.score f)

theorem Tree.score_real (x : Tree T) (f : T → ℝ) : x.score f = x.total f := by
  induction x <;> simp only [score,total, *]

def Tree.depth : Tree T → ℕ
  | .leaf _ => 0
  | .unary _ x => x.depth + 1
  | .split _ x y => max x.depth y.depth + 1

namespace System
variable (G : System S T)

/-- A tuple can start a derivation at its source state by using optimal
entries at its children. Each possible output is a genuine tree. -/
inductive Extension (t : T) : Tree T → Prop
  | leaf (h : G.kids t = .leaf) : Extension t (.leaf t)
  | unary {s : S} {x : Tree T} (h : G.kids t = .unary s) (hx : G.Valid s x) :
      Extension t (.unary t x)
  | split {s r : S} {x y : Tree T} (h : G.kids t = .split s r)
      (hx : G.Valid s x) (hy : G.Valid r y) : Extension t (.split t x y)

abbrev Entry (T R : Type) := Option (Tree T × R)

structure Table (S T R : Type) where
  lookup : S → Entry T R
  answer : Entry T R
  visits : ℕ

def above (t u : T) : Bool := decide (G.height (G.src u) ≤ G.height (G.src t))

def ordered (ts : List T) := ts.mergeSort G.above

section Algorithm
variable [Add R] (f : T → R)

def offer (below : S → Entry T R) (t : T) : Entry T R :=
  match G.kids t with
  | .leaf => some (.leaf t, f t)
  | .unary s =>
    match below s with
    | none => none
    | some (x,a) => some (.unary t x, f t + a)
  | .split s r =>
    match below s, below r with
    | some (x,a), some (y,b) => some (.split t x y, f t + (a+b))
    | _, _ => none

variable [LinearOrder R]

def better : Entry T R → Entry T R → Entry T R
  | none,y => y
  | x,none => x
  | some (x,a),some (y,b) => if b ≤ a then some (x,a) else some (y,b)

variable [DecidableEq S] [DecidablePred G.root]

def insert (t : T) (tab : Table S T R) : Table S T R :=
  let v := G.offer f tab.lookup t
  ⟨Function.update tab.lookup (G.src t) (better v (tab.lookup (G.src t))),
   if G.root (G.src t) then better v tab.answer else tab.answer,
   tab.visits + 1⟩

/-- Lean compiles the right fold to a reverse and a tail-recursive left fold. -/
def scan (ts : List T) : Table S T R :=
  ts.foldr (G.insert f) ⟨fun _ => none,none,0⟩

theorem scan_cons (t : T) (ts : List T) :
    G.scan f (t :: ts) = G.insert f t (G.scan f ts) := rfl

def solve (ts : List T) : Table S T R := G.scan f (G.ordered ts)

theorem scan_visits (ts : List T) : (G.scan f ts).visits = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [scan_cons]; exact congrArg Nat.succ ih

/-- Visits count the offers evaluated after sorting. List generation,
sorting, table lookups and unfolding shared witness subtrees are separate. -/
theorem solve_visits (ts : List T) : (G.solve f ts).visits = ts.length := by
  rw [solve,scan_visits,ordered,List.length_mergeSort]

end Algorithm

section Correctness
variable [Add R] [LinearOrder R] {G} {f : T → R}

/-- The empty entry is a certificate that the class contains no tree. -/
def Best (f : T → R) (P : Tree T → Prop) : Entry T R → Prop
  | none => ¬ ∃ x, P x
  | some (x,a) => P x ∧ x.score f = a ∧ ∀ y, P y → y.score f ≤ a

theorem Best.congr {P Q : Tree T → Prop} {e : Entry T R} (h : Best f P e)
    (he : ∀ x, P x ↔ Q x) : Best f Q e := by
  rwa [← show P = Q from funext (fun x => propext (he x))]

theorem better_best {P Q : Tree T → Prop} {x y : Entry T R}
    (hx : Best f P x) (hy : Best f Q y) :
    Best f (fun t => P t ∨ Q t) (better x y) := by
  match x,y with
  | none,none =>
    rintro ⟨z,h|h⟩
    · exact hx ⟨z,h⟩
    · exact hy ⟨z,h⟩
  | none,some (z,b) =>
    obtain ⟨hz,hb,hm⟩ := hy
    refine ⟨.inr hz,hb,?_⟩
    rintro t (h|h)
    · exact (hx ⟨t,h⟩).elim
    · exact hm t h
  | some (z,b),none =>
    obtain ⟨hz,hb,hm⟩ := hx
    refine ⟨.inl hz,hb,?_⟩
    rintro t (h|h)
    · exact hm t h
    · exact (hy ⟨t,h⟩).elim
  | some (t,a),some (u,b) =>
    obtain ⟨ht,ha,hm⟩ := hx
    obtain ⟨hu,hb,hn⟩ := hy
    rw [better]
    split
    · refine ⟨.inl ht,ha,?_⟩
      rintro y (h|h)
      · exact hm y h
      · exact (hn y h).trans ‹_›
    · refine ⟨.inr hu,hb,?_⟩
      rintro y (h|h)
      · exact (hm y h).trans (le_of_not_ge ‹_›)
      · exact hn y h

variable [AddLeftMono R] [AddRightMono R]

theorem offer_best {below : S → Entry T R} (t : T)
    (hb : ∀ s, (G.kids t).Has s → Best f (G.Valid s) (below s)) :
    Best f (G.Extension t) (G.offer f below t) := by
  rw [offer]
  cases he : G.kids t with
  | leaf =>
    refine ⟨.leaf he,rfl,?_⟩
    intro z hz
    cases hz with
    | leaf => exact le_rfl
    | unary h | split h => simp [he] at h
  | unary s =>
    have hs := hb s (by rw [he]; exact rfl)
    dsimp only
    cases e : below s with
    | none =>
      rw [e] at hs
      rintro ⟨z,hz⟩
      cases hz with
      | leaf h | split h => simp [he] at h
      | unary h hx =>
        rw [he] at h
        cases h
        exact hs ⟨_,hx⟩
    | some p =>
      obtain ⟨x,a⟩ := p
      rw [e] at hs
      obtain ⟨hx,ha,hm⟩ := hs
      refine ⟨.unary he hx,congrArg (f t + ·) ha,?_⟩
      intro z hz
      cases hz with
      | leaf h | split h => simp [he] at h
      | unary h hy =>
        rw [he] at h
        cases h
        exact add_le_add_right (hm _ hy) _
  | split s r =>
    have hs := hb s (by rw [he]; exact Or.inl rfl)
    have hr := hb r (by rw [he]; exact Or.inr rfl)
    dsimp only
    cases es : below s with
    | none =>
      rw [es] at hs
      rintro ⟨z,hz⟩
      cases hz with
      | leaf h | unary h => simp [he] at h
      | split h hx _ =>
        rw [he] at h
        cases h
        exact hs ⟨_,hx⟩
    | some p =>
      obtain ⟨x,a⟩ := p
      rw [es] at hs
      cases er : below r with
      | none =>
        rw [er] at hr
        rintro ⟨z,hz⟩
        cases hz with
        | leaf h | unary h => simp [he] at h
        | split h _ hy =>
          rw [he] at h
          cases h
          exact hr ⟨_,hy⟩
      | some q =>
        obtain ⟨y,b⟩ := q
        rw [er] at hr
        obtain ⟨hx,ha,hm⟩ := hs
        obtain ⟨hy,hb',hn⟩ := hr
        refine ⟨.split he hx hy, by rw [Tree.score,ha,hb'],?_⟩
        intro z hz
        cases hz with
        | leaf h | unary h => simp [he] at h
        | split h hx' hy' =>
          rw [he] at h
          cases h
          exact add_le_add_right (add_le_add (hm _ hx') (hn _ hy')) _

end Correctness
end System
end IntervalSums.Flow
