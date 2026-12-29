/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowGlue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Selected observations and adaptive transcripts

An enlarged state includes the answers retained on an edge. A tuple can
use a larger set of answers, chosen adaptively. The edge-first hypothesis
is a combinatorial certificate. After fixing the edge transcript, the
tuple's possible complete transcripts are the disjoint leaves of a legal
decision tree. Its total mass follows by repeated single-request deletion.

We need no probability space realizing every potential request together.
-/

namespace IntervalSums.Flow
open Finset
noncomputable section

/-- Push masses through a finite map, keeping zero fibres. -/
def push {A B : Type} [Fintype A] [DecidableEq B] (p : A → B) (w : A → ℝ) (b : B) : ℝ :=
  ∑ a with p a = b, w a

theorem push_test {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → B) (w : A → ℝ) (g : B → ℝ) :
    ∑ b, push p w b * g b = ∑ a, w a * g (p a) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise univ p (fun a => w a * g (p a)))
  refine sum_congr rfl fun b _ => ?_
  rw [push, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem push_total {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → B) (w : A → ℝ) : ∑ b, push p w b = ∑ a, w a :=
  Finset.sum_fiberwise univ p w

def Branch.map {A B : Type} (p : A → B) : Branch A → Branch B
  | .leaf => .leaf
  | .unary x => .unary (p x)
  | .split x y => .split (p x) (p y)

namespace Tree
variable {A B : Type} (p : A → B)

def map : Tree A → Tree B
  | .leaf t => .leaf (p t)
  | .unary t x => .unary (p t) (map x)
  | .split t x y => .split (p t) (map x) (map y)

theorem map_top (x : Tree A) : (x.map p).top = p x.top := by cases x <;> rfl

theorem map_total (x : Tree A) (f : B → ℝ) :
    (x.map p).total f = x.total (fun t => f (p t)) := by
  induction x <;> simp_all [map, total]

end Tree

namespace System
variable {S T S' T' : Type} {G : System S T} {H : System S' T'}

/-- Erase the auxiliary information at states and tuples. -/
structure Projection (H : System S' T') (G : System S T) where
  state : S' → S
  tuple : T' → T
  src : ∀ t, G.src (tuple t) = state (H.src t)
  kids : ∀ t, G.kids (tuple t) = (H.kids t).map state
  root : ∀ s, H.root s → G.root (state s)

theorem Projection.valid (p : Projection H G) {s : S'} {x : Tree T'} (h : H.Valid s x) :
    G.Valid (p.state s) (x.map p.tuple) := by
  induction h with
  | leaf t he =>
    rw [← p.src, Tree.map]
    exact .leaf _ (by rw [p.kids, he]; rfl)
  | unary t he _ ih =>
    rw [← p.src, Tree.map]
    exact .unary _ (by rw [p.kids, he]; rfl) ih
  | split t he _ _ ih ih' =>
    rw [← p.src, Tree.map]
    exact .split _ (by rw [p.kids, he]; rfl) ih ih'

theorem Projection.accepted (p : Projection H G) {x : Tree T'} (h : H.Accepted x) :
    G.Accepted (x.map p.tuple) := by
  rw [Accepted, Tree.map_top, p.src]
  exact ⟨p.root _ h.1, p.valid h.2⟩

theorem Realizes.project [Fintype S] [Fintype T] [Fintype S'] [Fintype T']
    [DecidableEq S] [DecidableEq T] {L : Law (Tree T')} {ρ : S' → ℝ} {a : T' → ℝ}
    (h : H.Realizes L ρ a) (p : Projection H G) :
    G.Realizes (L.map (Tree.map p.tuple)) (push p.state ρ) (push p.tuple a) := by
  refine ⟨h.normal, fun i hi => p.accepted (h.supports i hi), ?_, ?_⟩
  · intro g
    simp only [Law.map_avg, Tree.map_top, p.src, push_test]
    exact h.roots (fun s => g (p.state s))
  · intro f
    simp only [Law.map_avg, Tree.map_total, push_test]
    exact h.tuples (fun t => f (p.tuple t))

/-- The three ports are distinct even if a tuple uses one state twice. -/
inductive Port where
  | source | left | right

def port (H : System S' T') (t : T') : Port → Option S'
  | .source => some (H.src t)
  | .left => match H.kids t with
    | .leaf => none
    | .unary x | .split x _ => some x
  | .right => match H.kids t with
    | .split _ y => some y
    | _ => none

end System

/-- A context records a request and its answers. A legal refinement is
one simultaneous request of any finite answer type. Its mass equation
is the local marginalization constraint. -/
structure Table (C : Type) where
  mass : C → ℝ
  nonneg : ∀ c, 0 ≤ mass c
  legal : C → {A : Type} → (A → C) → Prop
  marginal : ∀ c {A : Type} [Fintype A] (next : A → C), legal c next →
    ∑ a, mass (next a) = mass c

namespace Table
variable {C D : Type} [DecidableEq D] (W : Table C) (entry : D → C)

/-- A decision tree reading from a given context down to a set of
complete transcripts. Queries can depend on all earlier answers.
Forbidden branches can have no realized transcript. -/
inductive Read : C → Finset D → Prop
  | done (i : D) : Read (entry i) {i}
  | impossible {c} (hz : W.mass c = 0) : Read c ∅
  | ask {c} {A : Type} [Fintype A] {next : A → C} {parts : A → Finset D}
      (hl : W.legal c next) (hd : (↑(univ : Finset A) : Set A).PairwiseDisjoint parts)
      (hs : ∀ a, Read (next a) (parts a)) : Read c (univ.biUnion parts)

variable {W entry}

theorem Read.total {c : C} {d : Finset D} (h : W.Read entry c d) :
    ∑ i ∈ d, W.mass (entry i) = W.mass c := by
  induction h with
  | done => exact sum_singleton _ _
  | impossible hz => rw [sum_empty, hz]
  | ask hl hd _ ih =>
    rw [sum_biUnion hd]
    exact (sum_congr rfl fun i _ => ih i).trans (W.marginal _ _ hl)

end Table

namespace System
variable {S T S' T' C : Type} {G : System S T} {H : System S' T'}
  [Fintype S] [Fintype T] [Fintype S'] [Fintype T']
  [DecidableEq S] [DecidableEq T] [DecidableEq S'] [DecidableEq T']

/-- For each ordinary tuple, we may read the entire transcript starting at
the empty request. For each fixed edge transcript, the remaining probes
can be read starting with that edge request and its answers. For absent
ports and incompatible states use impossible entries of mass zero. -/
structure Selection (p : Projection H G) (W : Table C) where
  empty : T → C
  full : T' → C
  edge : T → Port → S' → C
  initial : S' → ℝ
  initial_nonneg : ∀ s, 0 ≤ initial s
  initial_support : ∀ s, 0 < initial s → H.root s
  initial_total : ∑ s, initial s = 1
  complete : ∀ t, W.Read full (empty t) (univ.filter fun u => p.tuple u = t)
  edge_first : ∀ t i s, W.Read full (edge t i s)
    ((univ.filter fun u => H.port u i = some s).filter fun u => p.tuple u = t)
  agree : ∀ s, (∑ t, W.mass (edge t .source s)) = initial s +
    ∑ t, (W.mass (edge t .left s) + W.mass (edge t .right s))

namespace Selection
variable {p : Projection H G} {W : Table C} (q : Selection p W)

/-- The mass assigned to a complete transcript is the table entry
for precisely the request made on that transcript. -/
def weight (u : T') := W.mass (q.full u)

omit [Fintype S] [DecidableEq S] in
theorem recover : push p.tuple q.weight = fun t => W.mass (q.empty t) := by
  funext t
  exact (q.complete t).total

omit [Fintype S] [DecidableEq S] in
theorem port_mass (i : Port) (s : S') :
    ∑ t, W.mass (q.edge t i s) = ∑ u with H.port u i = some s, q.weight u := by
  refine Eq.trans ?_ (Finset.sum_fiberwise _ p.tuple q.weight)
  exact sum_congr rfl fun t _ => (q.edge_first t i s).total.symm

omit [Fintype S] [DecidableEq S] in
theorem feasible : H.Feasible q.initial q.weight := by
  refine ⟨fun _ => W.nonneg _, q.initial_nonneg, q.initial_support, q.initial_total, ?_⟩
  intro s
  have ha := q.agree s
  rw [sum_add_distrib, q.port_mass, q.port_mass, q.port_mass] at ha
  have hs : (∑ u with H.port u .source = some s, q.weight u) = H.mass q.weight s := by
    exact sum_subtype _ (p := fun u => H.src u = s) (fun u => by simp [port]) q.weight
  rw [hs] at ha
  rw [ha, sum_filter, sum_filter, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  cases hk : H.kids u <;> simp [port, hk, Branch.multiplicity, Branch.sum, mul_add, mul_ite]

/-- A *single* sampled tree witnesses both the selected tuple law and,
after erasure, all ordinary tuple masses. -/
theorem glue : ∃ L, H.Realizes L q.initial q.weight ∧
    G.Realizes (L.map (Tree.map p.tuple)) (push p.state q.initial)
      (fun t => W.mass (q.empty t)) := by
  refine ⟨q.feasible.law, q.feasible.realizes, ?_⟩
  rw [← q.recover]
  exact q.feasible.realizes.project p

end Selection
end System
end
end IntervalSums.Flow
