/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Std

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Maximizing a sum of local costs on permitted transition trees

At each height and state the input lists the permitted tuples. A tuple carries a
label, a local score, and the states of its zero, one or two children. Labels
can include witnesses for local decisions such as a path inside a leaf.

The algorithm tabulates the optimal tree and its score together. Each entry
points to trees in the previous layer, so a lookup need not evaluate their
scores again. `none` represents infeasibility, including for a child required
below height zero. No lower bound on local scores is needed.

This module concerns the recursion in Section 3 once the tuple lists are given.
The exact count is for visits to tuples, excluding their generation, arithmetic
bit costs, table indexing and expansion of the final witness.
-/

namespace IntervalSums.Bellman

variable {S A R : Type}

/-- The elementary order laws used by the recursion. -/
structure Laws (R : Type) [LE R] [Add R] : Prop where
  refl : ∀ a : R, a ≤ a
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  total : ∀ a b : R, a ≤ b ∨ b ≤ a
  add : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d

/-- A tuple in a transition list, with its label in `A` and score in `R`. -/
inductive Rule (S A R : Type) where
  | leaf (label : A) (weight : R)
  | unary (label : A) (weight : R) (child : S)
  | split (label : A) (weight : R) (left right : S)

/-- Witnesses keep both child states even when they coincide. -/
inductive Tree (S A R : Type) where
  | leaf (label : A) (weight : R)
  | unary (label : A) (weight : R) (child : S) (subtree : Tree S A R)
  | split (label : A) (weight : R) (left right : S) (lhs rhs : Tree S A R)

/-- Independent evaluation from the witness, without reading any table. -/
def Tree.score [Add R] : Tree S A R → R
  | .leaf _ b => b
  | .unary _ b _ t => b + t.score
  | .split _ b _ _ l r => b + (l.score + r.score)

/-- A legal expansion of a single rule given a predicate on child trees. -/
inductive Expands (P : S → Tree S A R → Prop) : Rule S A R → Tree S A R → Prop where
  | leaf (a b) : Expands P (.leaf a b) (.leaf a b)
  | unary (a b c) {t} (ht : P c t) : Expands P (.unary a b c) (.unary a b c t)
  | split (a b x y) {l r} (hl : P x l) (hr : P y r) :
      Expands P (.split a b x y) (.split a b x y l r)

/-- A tree is valid when every node uses a listed tuple and each edge
decreases the remaining height by one. Leaf tuples are allowed at any height
where they are listed. -/
def Valid (rules : Nat → S → List (Rule S A R)) : Nat → S → Tree S A R → Prop
  | 0, s, t => ∃ r ∈ rules 0 s, Expands (fun _ _ => False) r t
  | h+1, s, t => ∃ r ∈ rules (h+1) s, Expands (Valid rules h) r t

abbrev Entry (S A R : Type) := Option (Tree S A R × R)
abbrev Table (S A R : Type) := List (S × Entry S A R)

/-- An index search compares states only, never labels, trees or scores. -/
def readTable [DecidableEq S] : Table S A R → S → Entry S A R
  | [], _ => none
  | (key, v) :: rest, s => if s = key then v else readTable rest s

section Algorithm

variable [Add R] [LE R] [DecidableLE R]

/-- Offer the best extension of the specified tuple. -/
def offer (below : S → Entry S A R) : Rule S A R → Entry S A R
  | .leaf a b => some (.leaf a b, b)
  | .unary a b c =>
    match below c with
    | none => none
    | some (t, v) => some (.unary a b c t, b + v)
  | .split a b x y =>
    match below x, below y with
    | some (l, u), some (r, v) => some (.split a b x y l r, b + (u + v))
    | _, _ => none

/-- Break score ties in favor of the earlier tuple. -/
def pick : Entry S A R → Entry S A R → Entry S A R
  | none, y => y
  | x, none => x
  | some (t, u), some (z, v) =>
    if v ≤ u then some (t, u) else some (z, v)

/-- Scan all tuples at one state, recording how many we visited. -/
def scan (below : S → Entry S A R) : List (Rule S A R) → Entry S A R × Nat
  | [] => (none, 0)
  | r :: rs =>
    let tail := scan below rs
    (pick (offer below r) tail.1, tail.2 + 1)

/-- Evaluate a layer once, including entries for infeasible states. -/
def layer (below : S → Entry S A R) (row : S → List (Rule S A R)) :
    List S → Table S A R × Nat
  | [] => ([], 0)
  | s :: ss =>
    let cell := scan below (row s)
    let rest := layer below row ss
    ((s, cell.1) :: rest.1, cell.2 + rest.2)

variable [DecidableEq S]

/-- For each height, materialize the whole preceding layer before scanning the
current one. The second projection accumulates visits across all layers. -/
def build (states : List S) (rules : Nat → S → List (Rule S A R)) :
    Nat → Table S A R × Nat
  | 0 => layer (fun _ => none) (rules 0) states
  | h+1 =>
    let prev := build states rules h
    let cur := layer (readTable prev.1) (rules (h+1)) states
    (cur.1, prev.2 + cur.2)

/-- Solve at a prescribed root. A list of accepting roots can be represented
by a fresh parent with a unary rule for each such root. -/
def solve (states : List S) (rules : Nat → S → List (Rule S A R)) (h : Nat) (s : S) :
    Entry S A R :=
  readTable (build states rules h).1 s

end Algorithm

section Correctness

variable [Add R] [LE R]

/-- Specification of a table entry for a set of candidate trees. -/
def Best (P : Tree S A R → Prop) : Entry S A R → Prop
  | none => ¬ ∃ t, P t
  | some (t, v) => P t ∧ t.score = v ∧ ∀ z, P z → z.score ≤ v

private theorem offer_best (ord : Laws R) {P : S → Tree S A R → Prop}
    {below : S → Entry S A R} (hb : ∀ s, Best (P s) (below s)) (r : Rule S A R) :
    Best (Expands P r) (offer below r) := by
  cases r with
  | leaf a b =>
    refine ⟨.leaf a b, rfl, ?_⟩
    intro z hz
    cases hz
    exact ord.refl b
  | unary a b c =>
    have hc := hb c
    cases ec : below c with
    | none =>
      rw [ec] at hc
      simp only [offer, ec, Best]
      rintro ⟨z, hz⟩
      cases hz with
      | unary _ _ _ ht => exact hc ⟨_, ht⟩
    | some p =>
      obtain ⟨t, v⟩ := p
      rw [ec] at hc
      obtain ⟨ht, hv, hmax⟩ := hc
      simp only [offer, ec, Best]
      refine ⟨.unary a b c ht, congrArg (b + ·) hv, ?_⟩
      intro z hz
      cases hz with
      | unary _ _ _ hw => exact ord.add (ord.refl b) (hmax _ hw)
  | split a b x y =>
    have hx := hb x
    have hy := hb y
    cases ex : below x with
    | none =>
      rw [ex] at hx
      simp only [offer, ex, Best]
      rintro ⟨z, hz⟩
      cases hz with
      | split _ _ _ _ hl _ => exact hx ⟨_, hl⟩
    | some p =>
      obtain ⟨l, u⟩ := p
      rw [ex] at hx
      cases ey : below y with
      | none =>
        rw [ey] at hy
        simp only [offer, ex, ey, Best]
        rintro ⟨z, hz⟩
        cases hz with
        | split _ _ _ _ _ hr => exact hy ⟨_, hr⟩
      | some q =>
        obtain ⟨r, v⟩ := q
        rw [ey] at hy
        obtain ⟨hl, hu, hleft⟩ := hx
        obtain ⟨hr, hv, hright⟩ := hy
        simp only [offer, ex, ey, Best]
        refine ⟨.split a b x y hl hr, ?_, ?_⟩
        · simp only [Tree.score, hu, hv]
        · intro z hz
          cases hz with
          | split _ _ _ _ hi hj =>
            exact ord.add (ord.refl b) (ord.add (hleft _ hi) (hright _ hj))

variable [DecidableLE R]

private theorem pick_best (ord : Laws R) {P Q : Tree S A R → Prop}
    {x y : Entry S A R} (hx : Best P x) (hy : Best Q y) :
    Best (fun t => P t ∨ Q t) (pick x y) := by
  match x, y with
  | none, none =>
    rintro ⟨z, hp | hq⟩
    · exact hx ⟨z, hp⟩
    · exact hy ⟨z, hq⟩
  | none, some (z, v) =>
    obtain ⟨hz, hv, hq⟩ := hy
    refine ⟨.inr hz, hv, ?_⟩
    rintro t (h | h)
    · exact False.elim (hx ⟨t, h⟩)
    · exact hq _ h
  | some (t, u), none =>
    obtain ⟨ht, hu, hp⟩ := hx
    refine ⟨.inl ht, hu, ?_⟩
    rintro z (h | h)
    · exact hp _ h
    · exact False.elim (hy ⟨z, h⟩)
  | some (t, u), some (z, v) =>
    obtain ⟨ht, hu, hp⟩ := hx
    obtain ⟨hz, hv, hq⟩ := hy
    simp only [pick]
    split
    · rename_i hle
      refine ⟨.inl ht, hu, ?_⟩
      rintro w (h | h)
      · exact hp _ h
      · exact ord.trans (hq _ h) hle
    · rename_i hn
      refine ⟨.inr hz, hv, ?_⟩
      rintro w (h | h)
      · exact ord.trans (hp _ h) ((ord.total u v).resolve_right hn)
      · exact hq _ h

private theorem scan_best (ord : Laws R) {P : S → Tree S A R → Prop}
    {below : S → Entry S A R} (hb : ∀ s, Best (P s) (below s)) (rs : List (Rule S A R)) :
    Best (fun t => ∃ r ∈ rs, Expands P r t) (scan below rs).1 := by
  induction rs with
  | nil => simp [scan, Best]
  | cons r rs ih =>
    simp only [scan, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    exact pick_best ord (offer_best ord hb r) ih

variable [DecidableEq S]

private theorem read_layer (below : S → Entry S A R) (row : S → List (Rule S A R))
    {states : List S} {s : S} (hs : s ∈ states) :
    readTable (layer below row states).1 s = (scan below (row s)).1 := by
  induction states with
  | nil => cases hs
  | cons key rest ih =>
    simp only [layer, readTable]
    split
    · rename_i he
      rw [he]
    · rename_i hn
      exact ih ((List.mem_cons.mp hs).resolve_left hn)

variable {states : List S} {rules : Nat → S → List (Rule S A R)} {h : Nat} {s : S}

/-- Every entry of the computed table satisfies the optimality specification. -/
theorem solve_best (ord : Laws R) (hs : ∀ s, s ∈ states) (h : Nat) (s : S) :
    Best (Valid rules h s) (solve states rules h s) := by
  induction h generalizing s with
  | zero =>
    simp only [solve, build, read_layer _ _ (hs s)]
    exact scan_best (P := fun _ _ => False) (below := fun _ => none) ord
      (fun _ ⟨_, e⟩ => e) (rules 0 s)
  | succ h ih =>
    simp only [solve, build, read_layer _ _ (hs s)]
    exact scan_best ord ih (rules (h+1) s)

/-- A success returns a legal witness, its actual score and a simultaneous
upper bound on the scores of every legal witness for the same root. -/
theorem solve_some (ord : Laws R) (hs : ∀ s, s ∈ states) {t : Tree S A R} {v : R}
    (e : solve states rules h s = some (t, v)) :
    Valid rules h s t ∧ t.score = v ∧ ∀ z, Valid rules h s z → z.score ≤ v := by
  have hb := solve_best (rules := rules) ord hs h s
  rw [e] at hb
  exact hb

/-- Failure is equivalent to infeasibility. -/
theorem solve_none_iff (ord : Laws R) (hs : ∀ s, s ∈ states) :
    solve states rules h s = none ↔ ¬ ∃ t, Valid rules h s t := by
  have hb := solve_best (rules := rules) ord hs h s
  cases e : solve states rules h s with
  | none =>
    rw [e] at hb
    exact ⟨fun _ => hb, fun _ => rfl⟩
  | some p =>
    obtain ⟨t, v⟩ := p
    have ht := (solve_some ord hs e).1
    exact ⟨(by intro h; cases h), fun hn => False.elim (hn ⟨_, ht⟩)⟩

/-- If any witness is known, the actual deterministic result attains a maximum. -/
theorem solve_exists (ord : Laws R) (hs : ∀ s, s ∈ states)
    (feasible : ∃ t, Valid rules h s t) :
    ∃ t v, solve states rules h s = some (t, v) ∧ Valid rules h s t ∧
      t.score = v ∧ ∀ z, Valid rules h s z → z.score ≤ v := by
  cases e : solve states rules h s with
  | none => exact False.elim ((solve_none_iff ord hs).mp e feasible)
  | some p =>
    obtain ⟨t, v⟩ := p
    exact ⟨t, v, rfl, solve_some ord hs e⟩

end Correctness

section Accounting

variable [Add R] [LE R] [DecidableLE R]

theorem scan_visits (below : S → Entry S A R) (rs : List (Rule S A R)) :
    (scan below rs).2 = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [scan, ih, List.length_cons]

theorem layer_visits (below : S → Entry S A R) (row : S → List (Rule S A R))
    (states : List S) :
    (layer below row states).2 = (states.map fun s => (row s).length).sum := by
  induction states with
  | nil => rfl
  | cons s ss ih => simp only [layer, ih, scan_visits, List.map_cons, List.sum_cons]

theorem layer_length (below : S → Entry S A R) (row : S → List (Rule S A R))
    (states : List S) : (layer below row states).1.length = states.length := by
  induction states with
  | nil => rfl
  | cons s ss ih => simp only [layer, ih, List.length_cons]

variable [DecidableEq S]

/-- Every materialized layer has one entry for each listed state. -/
theorem build_length (states : List S) (rules : Nat → S → List (Rule S A R)) (h : Nat) :
    (build states rules h).1.length = states.length := by
  cases h <;> simp only [build, layer_length]

/-- Count every listed transition exactly once per occurrence of its state
in the state list, regardless of ties or infeasible children. -/
theorem build_visits (states : List S) (rules : Nat → S → List (Rule S A R)) (h : Nat) :
    (build states rules h).2 =
      ((List.range (h+1)).map fun i => (states.map fun s => (rules i s).length).sum).sum := by
  induction h with
  | zero => simp [build, layer_visits, List.range_succ]
  | succ h ih =>
    rw [List.range_succ]
    simp only [build, ih, layer_visits, List.map_append, List.sum_append_nat, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

private theorem sum_bound {X : Type} (xs : List X) (f : X → Nat) (m : Nat)
    (bound : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (List.forall_mem_cons.mp bound).2)
      (List.forall_mem_cons.mp bound).1

/-- A bound for the full run from the number of tuples per state and layer. -/
theorem build_visits_le (states : List S) (rules : Nat → S → List (Rule S A R))
    (h m : Nat) (bound : ∀ i ≤ h, ∀ s ∈ states, (rules i s).length ≤ m) :
    (build states rules h).2 ≤ (h+1) * states.length * m := by
  rw [build_visits, Nat.mul_assoc]
  have estimate := sum_bound (List.range (h+1))
    (fun i => (states.map fun s => (rules i s).length).sum) (states.length * m)
    (fun i hi => sum_bound states (fun s => (rules i s).length) m
      (bound i (Nat.le_of_lt_succ (List.mem_range.mp hi))))
  rw [List.length_range] at estimate
  exact estimate

end Accounting

end IntervalSums.Bellman
