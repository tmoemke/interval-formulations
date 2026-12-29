/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness and bounds for the acyclic solver

The invariant is local to a suffix of the ordered tuple list. In each
state it optimizes over derivations whose top tuple is in the suffix.
All lower tuples are already in the suffix, so the two children may be
optimized independently even when their states coincide.
-/

namespace IntervalSums.Flow.System
variable {S T R : Type} {G : System S T} {s : S} {x : Tree T}

theorem Valid.extension (hx : G.Valid s x) : G.Extension x.top x := by
  cases hx with
  | leaf _ h => exact .leaf h
  | unary _ h hx => exact .unary h hx
  | split _ h hx hy => exact .split h hx hy

theorem extension_iff (G : System S T) (t : T) (x : Tree T) :
    G.Extension t x ↔ G.Valid (G.src t) x ∧ x.top = t := by
  constructor
  · intro h
    cases h with
    | leaf h => exact ⟨.leaf _ h,rfl⟩
    | unary h hx => exact ⟨.unary _ h hx,rfl⟩
    | split h hx hy => exact ⟨.split _ h hx hy,rfl⟩
  · rintro ⟨h, rfl⟩
    exact h.extension

section Ordering
variable (G)

def Descending (ts : List T) : Prop :=
  ts.Pairwise (fun a b => G.height (G.src b) ≤ G.height (G.src a))

def ClosedBelow (ts : List T) : Prop :=
  ∀ t ∈ ts, ∀ u, G.height (G.src u) < G.height (G.src t) → u ∈ ts

theorem ordered_descending (ts : List T) : G.Descending (G.ordered ts) := by
  have h := List.pairwise_mergeSort (le := G.above)
    (by intro a b c hab hbc; simp only [above,decide_eq_true_eq] at *; exact hbc.trans hab)
    (by intro a b; simp [above]; omega) ts
  simpa only [ordered,Descending,above,decide_eq_true_eq] using h

variable {G} {t : T} {ts : List T}

theorem ClosedBelow.tail (h : G.ClosedBelow (t :: ts)) (hd : G.Descending (t :: ts)) :
    G.ClosedBelow ts := by
  intro v hv u hu
  have hle := (List.pairwise_cons.mp hd).1 v hv
  rcases List.mem_cons.mp (h v (.tail _ hv) u hu) with rfl|hu'
  · exact (not_lt_of_ge hle hu).elim
  · exact hu'

theorem ClosedBelow.child (h : G.ClosedBelow (t :: ts)) (hk : (G.kids t).Has s)
    (hx : G.Valid s x) : x.top ∈ ts := by
  have hlt : G.height (G.src x.top) < G.height (G.src t) := hx.top.symm ▸ G.down t s hk
  rcases List.mem_cons.mp (h t (.head _) x.top hlt) with he|hu
  · rw [he] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact hu

end Ordering

section Correctness
variable [Add R] [LinearOrder R]

structure Good (G : System S T) (f : T → R) (ts : List T) (tab : Table S T R) : Prop where
  lookup : ∀ s, Best f (fun x => G.Valid s x ∧ x.top ∈ ts) (tab.lookup s)
  answer : Best f (fun x => G.Accepted x ∧ x.top ∈ ts) tab.answer

variable [AddLeftMono R] [AddRightMono R] [DecidableEq S] (G) [DecidablePred G.root]
  (f : T → R)

theorem scan_good (ts : List T) (hd : G.Descending ts) (hc : G.ClosedBelow ts) :
    G.Good f ts (G.scan f ts) := by
  induction ts with
  | nil => constructor <;> simp [scan,Best]
  | cons t ts ih =>
    have hg := ih (List.pairwise_cons.mp hd).2 (hc.tail hd)
    have ho : Best f (G.Extension t) (G.offer f (G.scan f ts).lookup t) := by
      apply offer_best
      intro s hk
      exact (hg.lookup s).congr fun x => ⟨And.left,fun hx => ⟨hx,hc.child hk hx⟩⟩
    rw [scan_cons]
    constructor
    · intro s
      simp only [insert,Function.update_apply]
      split
      · subst s
        refine (better_best ho (hg.lookup (G.src t))).congr ?_
        intro x
        rw [extension_iff,List.mem_cons]
        exact and_or_left.symm
      · rename_i hne
        refine (hg.lookup s).congr ?_
        intro x
        rw [List.mem_cons]
        exact ⟨fun ⟨hx,h⟩ => ⟨hx,.inr h⟩,fun ⟨hx,h⟩ =>
          ⟨hx,h.resolve_left fun he => hne (hx.top.symm.trans (congrArg G.src he))⟩⟩
    · simp only [insert]
      split
      · rename_i hroot
        refine (better_best ho hg.answer).congr ?_
        intro x
        rw [extension_iff,List.mem_cons]
        constructor
        · rintro (⟨hx,he⟩|⟨hx,he⟩)
          · exact ⟨by rw [Accepted,he]; exact ⟨hroot,hx⟩,.inl he⟩
          · exact ⟨hx,.inr he⟩
        · rintro ⟨hx,he|he⟩
          · exact .inl ⟨he ▸ hx.2,he⟩
          · exact .inr ⟨hx,he⟩
      · rename_i hroot
        refine hg.answer.congr ?_
        intro x
        rw [List.mem_cons]
        exact ⟨fun ⟨hx,h⟩ => ⟨hx,.inr h⟩,fun ⟨hx,h⟩ =>
          ⟨hx,h.resolve_left fun he => hroot (he ▸ hx.1)⟩⟩

/-- State-wise and global optimality, including the empty cases. The
enumeration may contain duplicates and need not be sorted. -/
theorem solve_good (ts : List T) (hall : ∀ t, t ∈ ts) :
    (∀ s, Best f (G.Valid s) ((G.solve f ts).lookup s)) ∧
      Best f G.Accepted (G.solve f ts).answer := by
  have hmem : ∀ t, t ∈ G.ordered ts := fun t => List.mem_mergeSort.mpr (hall t)
  have hg := G.scan_good f _ (G.ordered_descending ts) (fun _ _ u _ => hmem u)
  exact ⟨fun s => (hg.lookup s).congr fun _ => and_iff_left (hmem _),
    hg.answer.congr fun _ => and_iff_left (hmem _)⟩

theorem solve_none_iff (ts : List T) (hall : ∀ t, t ∈ ts) :
    (G.solve f ts).answer = none ↔ ¬ ∃ x, G.Accepted x := by
  have hb := (G.solve_good f ts hall).2
  cases he : (G.solve f ts).answer with
  | none => rw [he] at hb; exact iff_of_true rfl hb
  | some p =>
    obtain ⟨x,a⟩ := p
    rw [he] at hb
    exact iff_of_false (by simp) (fun h => h ⟨x,hb.1⟩)

theorem solve_optimal (ts : List T) (hall : ∀ t, t ∈ ts) {a : R}
    (ho : (G.solve f ts).answer = some (x,a)) :
    G.Accepted x ∧ x.score f = a ∧ ∀ y, G.Accepted y → y.score f ≤ a := by
  have hb := (G.solve_good f ts hall).2
  rw [ho] at hb
  exact hb

theorem solve_complete (ts : List T) (hall : ∀ t, t ∈ ts) (hx : G.Accepted x) :
    ∃ y a, (G.solve f ts).answer = some (y,a) ∧ G.Accepted y ∧
      y.score f = a ∧ ∀ z, G.Accepted z → z.score f ≤ a := by
  cases he : (G.solve f ts).answer with
  | none => exact ((G.solve_none_iff f ts hall).mp he ⟨x,hx⟩).elim
  | some p =>
    obtain ⟨y,a⟩ := p
    exact ⟨y,a,rfl,G.solve_optimal f ts hall he⟩

end Correctness

/-- Specialization to the additive outputs used in the flow formulation. -/
theorem solve_total [DecidableEq S] (G : System S T) [DecidablePred G.root]
    (f : T → ℝ) (ts : List T) (hall : ∀ t, t ∈ ts) {a : ℝ}
    (ho : (G.solve f ts).answer = some (x,a)) :
    G.Accepted x ∧ x.total f = a ∧ ∀ y, G.Accepted y → y.total f ≤ a := by
  simpa only [Tree.score_real] using G.solve_optimal f ts hall ho

section Bounds

theorem Valid.depth_le (hx : G.Valid s x) : x.depth ≤ G.height s := by
  induction hx with
  | leaf => exact Nat.zero_le _
  | @unary t s h _ _ ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (G.down t s (by rw [h]; exact rfl)))
  | @split t s r h _ _ _ _ ih ih' =>
    exact Nat.succ_le_of_lt (max_lt (ih.trans_lt (G.down t s (by rw [h]; exact Or.inl rfl)))
      (ih'.trans_lt (G.down t r (by rw [h]; exact Or.inr rfl))))

/-- Even when numerical heights are sparse, a path cannot repeat a state. -/
theorem Valid.depth_lt_card [Fintype S] (hx : G.Valid s x) : x.depth < Fintype.card S := by
  let below := fun s => Finset.univ.filter (fun q => G.height q ≤ G.height s)
  have strict : ∀ s r, G.height s < G.height r → (below s).card < (below r).card := by
    intro s r hsr
    apply Finset.card_lt_card
    have hsub : below s ⊆ below r := fun q hq => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2.trans hsr.le⟩
    exact (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨r,by simp [below],by simp [below,not_le.mpr hsr]⟩
  refine lt_of_lt_of_le ?_ (Finset.card_le_univ (below s))
  induction hx with
  | leaf t _ => exact Finset.card_pos.mpr ⟨G.src t,by simp [below]⟩
  | @unary t s h _ _ ih =>
    exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (strict _ _
      (G.down t s (by rw [h]; exact rfl)))
  | @split t s r h _ _ _ _ ih ih' =>
    rw [Tree.depth,← max_add_add_right]
    exact max_lt (lt_of_le_of_lt (Nat.succ_le_of_lt ih) (strict _ _
      (G.down t s (by rw [h]; exact Or.inl rfl))))
      (lt_of_le_of_lt (Nat.succ_le_of_lt ih') (strict _ _
      (G.down t r (by rw [h]; exact Or.inr rfl))))

variable [Add R] [LinearOrder R] [DecidableEq S] (G) [DecidablePred G.root] [Fintype T]

theorem solve_visits_card (f : T → R) (ts : List T) (hall : ∀ t, t ∈ ts) (hn : ts.Nodup) :
    (G.solve f ts).visits = Fintype.card T := by
  classical
  have h : ts.toFinset = Finset.univ := by ext t; simp [hall t]
  rw [solve_visits,← List.toFinset_card_of_nodup hn,h,Finset.card_univ]

end Bounds
end IntervalSums.Flow.System
