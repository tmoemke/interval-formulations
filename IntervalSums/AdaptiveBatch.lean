/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BatchFlow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Thresholds chosen from earlier walks

The threshold in a walk may depend on the complete transcripts of its
predecessors. An edge retains a predecessor-closed set of walks. The same
family of LP requests as for fixed thresholds suffices, even if different
tuples use different predecessor relations.
-/
namespace IntervalSums.Comparison.Batch
open Finset Flow System Transcript Adaptive
noncomputable section

variable {ι : Type} {p T d : ℕ}

abbrev TranscriptAnswers (ι : Type) (T : ℕ) := ι × Slot T → Reply

structure Search (ι : Type) (p T d : ℕ) where
  before : ι → ι → Prop
  rank : ι → ℕ
  decrease : ∀ i j, before i j → rank j < rank i
  tapes : ι → Tape p T
  choose : TranscriptAnswers ι T → ι → Number d
  earlier : ∀ i x y, (∀ j, before i j → ∀ u, x (j,u) = y (j,u)) → choose x i = choose y i

namespace Search
variable (a : Search ι p T d)

def depends (i j : ι × Slot T) := a.before i.1 j.1 ∨ dep i j

def order (i : ι × Slot T) :=
  a.rank i.1 * (univ.sup (time (T := T)) + 1) + time i.2

theorem decreases (i j : ι × Slot T) (h : a.depends i j) : a.order j < a.order i := by
  unfold order
  rcases h with h | ⟨he,ht⟩
  · have hh := Nat.mul_le_mul_right (univ.sup (time (T := T)) + 1)
      (Nat.succ_le_of_lt (a.decrease _ _ h))
    rw [Nat.succ_mul] at hh
    have := Finset.le_sup (f := time (T := T)) (mem_univ j.2)
    omega
  · rw [he]
    omega

def run (h : ℕ) (x : TranscriptAnswers ι T) := queries h a.tapes (a.choose x) x

theorem causal_run (h : ℕ) : CausalRel a.depends (a.run h) := by
  intro i x y he
  have ht := a.earlier i.1 x y (fun j hj u => he (j,u) (Or.inl hj))
  dsimp only [run,queries]
  rw [ht]
  exact script_causal _ _ _ _ _ _ fun j hj => he (i.1,j) (Or.inr ⟨rfl,hj⟩)

def Kept (s : Finset ι) := ∀ i ∈ s, ∀ j, a.before i j → j ∈ s

theorem closed {s : Finset ι} (hs : a.Kept s) : ClosedRel a.depends (s ×ˢ univ) := by
  intro i hi j hj
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  have h := (mem_product.mp hi).1
  rcases hj with hj | ⟨he,_⟩
  · exact hs _ h _ hj
  · rwa [he]

end Search

variable {S J C : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    [Fintype ι] [DecidableEq ι] (G : System S J) (h : ℕ) (keep : S → Finset ι)
    (entry : J → Record (ι × Slot T) (Probe T) Reply → C) (zero : C)

structure Forest (G : System S J) (keep : S → Finset ι) (p T d : ℕ) where
  node : J → Search ι p T d
  edge : S → Search ι p T d
  keepEdge : ∀ s, (edge s).Kept (keep s)
  keepNode : ∀ t i s, G.port t i = some s → (node t).Kept (keep s)
  shared : ∀ t i s, G.port t i = some s → ∀ r ∈ keep s,
    (node t).tapes r = (edge s).tapes r ∧ ∀ x, (node t).choose x r = (edge s).choose x r

def planForest (q : Forest G keep p T d) : Choice G (layout h keep entry zero) where
  f t := (q.node t).run h
  dep t := (q.node t).depends
  time t := (q.node t).order
  edge s := (q.edge s).run h
  causal t := (q.node t).causal_run h
  decreases t := (q.node t).decreases
  covered t r x := mem_support h (q.node t).tapes ((q.node t).choose x) r x
  closed := by
    intro t i
    unfold portSlots
    cases hs : G.port t i with
    | none => exact fun _ h => (notMem_empty _ h).elim
    | some s => exact (q.node t).closed (q.keepNode t i s hs)
  shared := by
    intro t i s hs x
    funext j
    by_cases hj : j.1 ∈ keep s
    · obtain ⟨ht,ha⟩ := q.shared t i s hs j.1 hj
      simp only [record,Search.run,queries,ht,ha]
    · simp [record,layout,hj]
  included s x := mem_support h (q.edge s).tapes ((q.edge s).choose x) _ x
  determined s _ _ he := record_congr ((q.edge s).causal_run h) ((q.edge s).closed (q.keepEdge s)) he

/-- The selected thresholds and tapes do not affect the table size.
The number of *reserved* walks is the parameter in this bound. -/
theorem lift_forest {W : Table C} {ρ : S → ℝ}
    (r : Equations G W (layout h keep entry zero) ρ) (q : Forest G keep p T d) :
    let b := layout h keep entry zero
    let a := planForest G h keep entry zero q
    b.allowed.card ≤ 2^((36*T+11) * Fintype.card ι) ∧
    ∃ L, (expand G (views G b)).Realizes L (Choice.initial ρ)
        (fun z => W.mass (full a.plan z)) ∧
      G.Realizes (L.map (Flow.Tree.map Prod.fst)) ρ
        (fun t => W.mass (entry t (blank _ _ _))) :=
  ⟨support_card ..,(planForest G h keep entry zero q).realize r⟩

end
end IntervalSums.Comparison.Batch
