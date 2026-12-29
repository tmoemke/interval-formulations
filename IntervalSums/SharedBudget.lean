/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.WalkAllocation
public import IntervalSums.Padding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Gluing adaptive searches with a shared walk budget

There are P named pivots and R walks available in total. The number of
walks used at each pivot may depend on earlier answers. An edge always
retains a fixed set of names, including the names of unused walks.
The dummy requests at those names have deterministic answers. They are
eliminated before a lookup, so the LP pays only for the used walks.
-/
namespace IntervalSums.Comparison.Batch.Budget
open Finset Flow System Transcript Adaptive Classical
noncomputable section

variable {P R p T d : ℕ}

structure Cut (P R p T d : ℕ) extends Search (Name P R) p T d where
  lengths : TranscriptAnswers (Name P R) T → Fin P → ℕ
  budget : ∀ x, (∑ i, lengths x i) ≤ R
  past : ∀ i x y, (∀ j, before i j → ∀ u, x (j,u) = y (j,u)) →
    lengths x i.1 = lengths y i.1

namespace Cut

variable (a : Cut P R p T d) (h : ℕ)

def ask (x : TranscriptAnswers (Name P R) T) (i : Name P R × Slot T) :=
  if i.1 ∈ active R (a.lengths x) then some (a.run h x i) else none

theorem causal_ask : CausalRel a.depends (a.ask h) := by
  intro i x y he
  have ht := a.past i.1 x y (fun j hj u => he (j,u) (Or.inl hj))
  simp only [ask,active,mem_filter,ht,a.causal_run h i x y he]

theorem covered (s : Finset (Name P R × Slot T)) (x : TranscriptAnswers (Name P R) T) :
    record (a.ask h) s x ∈ Padding.family (records P R h T) := by
  apply Padding.mem_family.mpr
  apply member (a.lengths x) (a.budget x)
  · intro i hi
    have he : (fun u => Padding.strip (record (a.ask h) s x) (i,u)) =
        record (script h (a.tapes i) (a.choose x i)) (row s i) (fun u => x (i,u)) := by
      funext u
      by_cases hu : (i,u) ∈ s <;>
        simp [Padding.strip,record,ask,hi,hu,Search.run,queries]
    rw [he]
    exact script_mem ..
  intro i hi u
  by_cases hu : (i,u) ∈ s <;> simp [Padding.strip,record,ask,hi,hu]

end Cut

variable {S J C : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    (G : System S J) (h : ℕ) (keep : S → Finset (Name P R))
    (entry : J → Entry P R T → C) (zero : C)

def small (h : ℕ) (keep : S → Finset (Name P R)) (entry : J → Entry P R T → C) (zero : C) :
    Layout S J (Name P R × Slot T) Reply (Probe T) C :=
  ⟨entry,records P R h T,fun s => keep s ×ˢ univ,zero⟩

structure Scheme (G : System S J) (keep : S → Finset (Name P R)) (p T d : ℕ) where
  node : J → Cut P R p T d
  edge : S → Cut P R p T d
  keepEdge : ∀ s, (edge s).Kept (keep s)
  keepNode : ∀ t i s, G.port t i = some s → (node t).Kept (keep s)
  shared : ∀ t i s, G.port t i = some s → ∀ r ∈ keep s,
    (node t).tapes r = (edge s).tapes r ∧ ∀ x,
      (node t).choose x r = (edge s).choose x r ∧
      (node t).lengths x r.1 = (edge s).lengths x r.1

def choice (q : Scheme G keep p T d) :
    Choice G (Padding.layout 0 (small h keep entry zero)) where
  f t := (q.node t).ask h
  dep t := (q.node t).depends
  time t := (q.node t).order
  edge s := (q.edge s).ask h
  causal t := (q.node t).causal_ask h
  decreases t := (q.node t).decreases
  covered t := (q.node t).covered h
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
      obtain ⟨he,hl⟩ := ha x
      simp only [record,Cut.ask,active,mem_filter,Search.run,queries,ht,he,hl]
    · simp [record,Padding.layout,small,hj]
  included s x := (q.edge s).covered h _ x
  determined s _ _ he := record_congr ((q.edge s).causal_ask h) ((q.edge s).closed (q.keepEdge s)) he

/-- Only the budget R enters the walk cost. There are P·R stable names,
of which at most R are used in each execution. The original LP masses
suffice for every choice of tapes, lengths and thresholds obeying the
edge agreements and the dependency order. -/
theorem lift {W : Table C} {ρ : S → ℝ}
    (r : Equations G W (small h keep entry zero) ρ) (q : Scheme G keep p T d) :
    let b := small h keep entry zero
    let a := choice G h keep entry zero q
    b.allowed.card ≤ 2^(P + R + (36*T+11) * R) ∧
    ∃ L, (expand G (views G b)).Realizes L (Choice.initial ρ)
        (fun z => W.mass (full a.plan z)) ∧
      G.Realizes (L.map (Flow.Tree.map Prod.fst)) ρ
        (fun t => W.mass (entry t (blank _ _ _))) := by
  refine ⟨records_card ..,?_⟩
  obtain ⟨L,hL,hG⟩ := (choice G h keep entry zero q).realize (Padding.equations 0 r)
  refine ⟨L,hL,?_⟩
  simpa only [Padding.layout,Padding.table,small,Padding.pack_blank] using hG

end
end IntervalSums.Comparison.Batch.Budget
