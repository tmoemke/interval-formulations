/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceOrigin
public import IntervalSums.OverlapVerificationRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Which verifier record crosses an edge?

The source root keeps the full transcript. A lower occurrence keeps
the transcript on a subset of the pivots at a smaller capacity.
The restriction is a partial function of the larger transcript alone.
On the physical source it is always defined.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Anchor.Subdivision
  Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

attribute [local instance] Policy.fin

namespace Origin

variable {m P : ℕ} {Ω Z : Type} {k : Fin (Full.cap m)}

def loc (k : Fin (Full.cap m)) : Option (Fin (m+1)) → Source m
  | none => top k
  | some i => ⟨k,.inr (.inl i)⟩

def row (k : Fin (Full.cap m)) : Option (Fin (m+1)) → Allocation (m-k.val/2)
  | none => topRow k
  | some i => (family m).verify k i

structure Scope (k : Fin (Full.cap m)) where
  level : Option (Fin (m+1))
  K : Finset (Fin (perfect (m-k.val/2)).size)
  pos : 0 < (row k level).selected
  room : K.card ≤ (row k level).selected

def full (k : Fin (Full.cap m)) : Scope k := ⟨none,univ,top_pos k,full_cap _⟩

def route {L e h : ℕ} {B : Type} (turn : B → Fin (2^L)) (b : B)
    (ht : h-e ≤ m-k.val/2) : Scope k :=
  ⟨some ⟨h-e,by omega⟩,MarkRoute.verificationSet turn h (m-k.val/2) e b,
    verify_pos ht,route_room turn h b⟩

variable (A : Origin P Ω k) (p : Policy) (s : Scope k)

abbrev Trace := Verification (row k s.level) A.H P k.val s.K

def scan (ω : Ω) : A.Trace s :=
  (A.W ω).edgeTrace (A.hz ω) p.α p.u A.seed (perfect_scale _ s.pos) s.room

def limit (v : A.FullTrace) : Option (A.Trace s) :=
  if he : ∃ w : A.Trace s, EdgeTrace.Child (subset_univ s.K) v w
  then some he.choose else none

theorem limit_actual (ω : Ω) :
    A.limit s (A.actual p ω) = some (A.scan p s ω) := by
  have hc : EdgeTrace.Child (subset_univ s.K) (A.actual p ω) (A.scan p s ω) :=
    (A.W ω).trace_child (A.hz ω) p.α p.u A.seed (perfect_scale _ s.pos)
      (perfect_scale _ (top_pos k)) s.room (full_cap _) _
  unfold limit
  split
  · rename_i h
    exact congrArg some (EdgeTrace.child_unique h.choose_spec hc)
  · rename_i h
    exact (h ⟨_,hc⟩).elim

def watchedCell (take : Z → A.Trace s) : CellRead P Ω Z A.headers (loc k s.level) := by
  rcases s with ⟨_|i,K,hb,hk⟩
  · exact ⟨Holder.phys A.headers (top k) A.W A.hz A.seed,
      fun z => inspect (topRow k) A.H A.W A.hz A.seed p.α p.u hb hk (take z),
      fun z => inspectOnly (topRow k) A.H A.W A.hz A.seed p.α p.u hb hk (take z)⟩
  exact ⟨Holder.phys A.headers (loc k (some i)) A.W A.hz A.seed,
    fun z => inspect ((family m).verify k i) A.H A.W A.hz A.seed p.α p.u hb hk (take z),
    fun z => inspectOnly ((family m).verify k i) A.H A.W A.hz A.seed p.α p.u hb hk (take z)⟩

def watched (take : Z → A.Trace s) : Layer m P Ω Z := Layer.single (A.watchedCell p s take)

theorem watched_mass (take : Z → A.Trace s) (z : Z) (ω : Ω) :
    (A.watched p s take).weight z ω = if A.scan p s ω = take z then 1 else 0 := by
  rw [watched,Layer.single_weight]
  rcases s with ⟨_|i,K,hb,hk⟩
  · exact inspect_weight (topRow k) A.H A.W A.hz A.seed p.α p.u hb hk _ ω
  exact inspect_weight ((family m).verify k i) A.H A.W A.hz A.seed p.α p.u hb hk _ ω

end Origin
end
end IntervalSums.Upper.NamedKey.GridFit
