/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Transcript
public import IntervalSums.Dependency

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Gluing dependency-closed views

A selector may be chosen after the table masses have been fixed. It
specifies the scripts at each tuple and the answer slots visible at each
of its ports. Balance is imposed on the restricted requests alone. The
full transcript masses then give a feasible flow on the expanded grammar.
-/
namespace IntervalSums.Flow.Transcript
open System Finset Comparison.Adaptive
noncomputable section

variable {S T C D A Q B : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    (G : System S T) (v : Views T D A B) (W : Table C)

structure Plan (T D A Q C : Type) [DecidableEq D] where
  entry : T → Record D Q A → C
  allowed : T → Finset (Record D Q A)
  dep : T → D → D → Prop
  time : T → D → ℕ
  script : T → (D → A) → D → Q
  keep : T → Port → Finset D

variable (q : Plan T D A Q C)

def full (z : T × (D → A)) := q.entry z.1 (record (q.script z.1) univ z.2)
def empty (t : T) := q.entry t (fun _ => none)

structure Legal : Prop where
  allowed : ∀ t, Allows W (q.entry t) (q.allowed t)
  causal : ∀ t, CausalRel (q.dep t) (q.script t)
  decreases : ∀ t i j, q.dep t i j → q.time t j < q.time t i
  covered : ∀ t s x, record (q.script t) s x ∈ q.allowed t
  closed : ∀ t i, ClosedRel (q.dep t) (q.keep t i)
  identifies : Identifies v q.keep

/-- Incompatible edges contribute no mass. On a compatible edge the
entry is the restriction to precisely the slots visible at that port. -/
structure Balance where
  edge : T → Port → S × B → C
  initial : S × B → ℝ
  root_nonneg : ∀ s, 0 ≤ initial s
  root_support : ∀ s, 0 < initial s → G.root s.1
  root_total : ∑ s, initial s = 1
  present : ∀ t i s, G.port t i = some s → ∀ x,
    edge t i (s,v t i x) = q.entry t (record (q.script t) (q.keep t i) x)
  absent : ∀ t i r, (¬ ∃ x, (expand G v).port (t,x) i = some r) → W.mass (edge t i r) = 0
  balance : ∀ r, (∑ t, W.mass (edge t .source r)) = initial r +
    ∑ t, (W.mass (edge t .left r) + W.mass (edge t .right r))

variable {G v W q}

omit [Fintype T] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B] in
theorem extend (h : Legal v W q) (t : T) (s : Finset D) (hs : ClosedRel (q.dep t) s)
    (x : D → A) :
    W.Read (full q) (q.entry t (record (q.script t) s x))
      ((completions s x).image (fun y => (t,y))) := by
  have hr := read_rel W _ _ (h.allowed t) (h.causal t) (h.decreases t) (h.covered t) hs x
  exact hr.rename _ (fun _ _ he => (Prod.mk.inj he).2) (fun _ => rfl)

def select [Nonempty A] (h : Legal v W q) (r : Balance G v W q) :
    Selection (forget G v) W where
  empty := empty q
  full := full q
  edge := r.edge
  initial := r.initial
  initial_nonneg := r.root_nonneg
  initial_support := r.root_support
  initial_total := r.root_total
  agree := r.balance
  complete t := by
    let x : D → A := fun _ => Classical.arbitrary A
    have H := extend h t ∅ (by simp [ClosedRel]) x
    have hc : completions ∅ x = univ := by ext; simp [mem_completions]
    have he : record (q.script t) ∅ x = fun _ => none := by ext; simp [record]
    have ht : univ.filter (fun u => (forget G v).tuple u = t) =
        univ.image (fun y : D → A => (t,y)) := by ext ⟨u,y⟩; simp [forget,eq_comm]
    rw [ht]
    rw [hc,he] at H
    exact H
  edge_first t i b := by
    by_cases hc : ∃ x, (expand G v).port (t,x) i = some b
    · obtain ⟨x,hx⟩ := hc
      rw [port] at hx
      cases he : G.port t i with
      | none => simp [he] at hx
      | some s =>
        rw [he,Option.map_some,Option.some.injEq] at hx
        subst b
        rw [fibre G v h.identifies t i x s he,r.present t i s he x]
        exact extend h t _ (h.closed t i) x
    · have he : ((univ.filter fun u => (expand G v).port u i = some b).filter
          fun u => (forget G v).tuple u = t) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨a,x⟩ hmem
        obtain ⟨ha,ht⟩ := mem_filter.mp hmem
        change a = t at ht
        subst a
        exact hc ⟨x,(mem_filter.mp ha).2⟩
      rw [he]
      exact .impossible (r.absent t i b hc)

theorem glue [Nonempty A] (h : Legal v W q) (r : Balance G v W q) :
    ∃ L, (expand G v).Realizes L r.initial (fun z => W.mass (full q z)) ∧
      G.Realizes (L.map (Tree.map Prod.fst)) (push Prod.fst r.initial)
        (fun t => W.mass (empty q t)) :=
  (select h r).glue

end
end IntervalSums.Flow.Transcript
