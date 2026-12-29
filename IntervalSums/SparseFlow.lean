/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SharedBudget
public import IntervalSums.SparseAllocation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing the support after fixing the LP

The LP contains a family of sparse requests, and edge equations for all
requests supported at each state. For analysis we can subsequently
choose fewer slots at each state. The chosen set of pivots and the
answers used at different tuples need not be the same.
-/
namespace IntervalSums.Comparison.Batch.Budget
open Finset Flow System Transcript Adaptive Classical
noncomputable section

variable {P R p T d v : ℕ}

def Cut.Thin (a : Cut P R p T d) (v : ℕ) :=
  ∀ x, (univ.filter fun i => 0 < a.lengths x i).card ≤ v

theorem Cut.cover_sparse (a : Cut P R p T d) (ha : a.Thin v) (h : ℕ)
    (s : Finset (Name P R × Slot T)) (x : TranscriptAnswers (Name P R) T) :
    record (a.ask h) s x ∈ Padding.family (sparse P R v h T) := by
  apply Padding.mem_family.mpr
  apply sparse_member (a.lengths x) (a.budget x) (ha x)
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

variable {S J C : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    {G : System S J} (h : ℕ) {keep : S → Finset (Name P R)}
    (entry : J → Entry P R T → C) (zero : C)

def limited (v h : ℕ) (keep : S → Finset (Name P R)) (entry : J → Entry P R T → C) (zero : C) :
    Layout S J (Name P R × Slot T) Reply (Probe T) C :=
  ⟨entry,sparse P R v h T,fun s => keep s ×ˢ univ,zero⟩

structure Scheme.Thin (q : Scheme G keep p T d) (v : ℕ) : Prop where
  node : ∀ j, (q.node j).Thin v
  edge : ∀ u, (q.edge u).Thin v

def narrow (q : Scheme G keep p T d) (hq : q.Thin v) :
    Choice G (Padding.layout 0 (limited v h keep entry zero)) where
  f t := (q.node t).ask h
  dep t := (q.node t).depends
  time t := (q.node t).order
  edge s := (q.edge s).ask h
  causal t := (q.node t).causal_ask h
  decreases t := (q.node t).decreases
  covered t := (q.node t).cover_sparse (hq.node t) h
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
    · simp [record,Padding.layout,limited,hj]
  included s x := (q.edge s).cover_sparse (hq.edge s) h _ x
  determined s _ _ he := record_congr ((q.edge s).causal_ask h) ((q.edge s).closed (q.keepEdge s)) he

variable {W : Table C} {ρ : S → ℝ} {all : S → Finset (Name P R)}

omit [DecidableEq J] in
theorem restrict (r : Equations G W (limited v h all entry zero) ρ)
    (sub : ∀ s, keep s ⊆ all s) :
    Equations G W (limited v h keep entry zero) ρ where
  legal := r.legal
  zero := r.zero
  nonneg := r.nonneg
  root := r.root
  total := r.total
  noRootSlot s hs := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have he : i ∈ (limited v h all entry zero).slots s :=
      mem_product.mpr ⟨sub s (mem_product.mp hi).1,mem_univ _⟩
    rw [r.noRootSlot s hs] at he
    exact notMem_empty _ he
  balance s c hc hs := r.balance s c hc (by
    intro i hi
    exact hs i (fun hk => hi (mem_product.mpr ⟨sub s (mem_product.mp hk).1,mem_univ _⟩)))

theorem sparse_lift {b : ℕ} (hp : P ≤ v*2^b)
    (r : Equations G W (limited v h all entry zero) ρ)
    (sub : ∀ s, keep s ⊆ all s) (q : Scheme G keep p T d) (hq : q.Thin v) :
    let a := narrow h entry zero q hq
    (limited v h all entry zero).allowed.card ≤ 2^(v*(b+3) + R + (36*T+11) * R) ∧
    ∃ L, (expand G (views G (limited v h keep entry zero))).Realizes L (Choice.initial ρ)
        (fun z => W.mass (full a.plan z)) ∧
      G.Realizes (L.map (Flow.Tree.map Prod.fst)) ρ
        (fun t => W.mass (entry t (blank _ _ _))) := by
  refine ⟨sparse_card R h T hp,?_⟩
  have he := Padding.equations 0 (restrict h entry zero r sub)
  obtain ⟨L,hL,hG⟩ := (narrow h entry zero q hq).realize he
  refine ⟨L,hL,?_⟩
  simpa only [Padding.layout,Padding.table,limited,Padding.pack_blank] using hG

end
end IntervalSums.Comparison.Batch.Budget
