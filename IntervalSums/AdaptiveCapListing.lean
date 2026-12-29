/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapLP
public import IntervalSums.MachineDepRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Printing a closed subgrammar
An explicit sparse description may omit unreachable vertices. Every
possible root and every outgoing rule of a listed state must be present.
The list of parts is kept in order, including repeated parts and letters. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine
variable {S R A : Type} {G : Grammar S R A}

structure Listing (G : Grammar S R A) where
  nodes : List S
  roots : List S
  arcs : List R
  nodup_nodes : nodes.Nodup
  nodup_roots : roots.Nodup
  nodup_arcs : arcs.Nodup
  roots_iff : ∀ s, s ∈ roots ↔ G.root s
  starts : ∀ s ∈ roots, s ∈ nodes
  arcs_iff : ∀ t, t ∈ arcs ↔ G.src t ∈ nodes
  closed : ∀ t ∈ arcs, ∀ s, Sum.inl s ∈ G.parts t → s ∈ nodes

namespace Listing

def part (e : S → Tape) (a : A → Tape) : S ⊕ A → Tape
  | .inl s => Frame.encode [false] (e s)
  | .inr z => Frame.encode [true] (a z)

/-- A sparse balance column. The head coefficient is +1 and each
child occurrence contributes -1. The first field is a unique rule name.
The second field carries an additive output, e.g. a vector of rationals. -/
def column (G : Grammar S R A) (e : S → Tape) (b : R → Tape) (a : A → Tape)
    (v : R → Tape) (t : R) : Tape :=
  Frame.encode (b t) (Frame.encode (v t) (Frame.encode (e (G.src t))
    (table (part e a) (G.parts t))))

/-- The first block names balance rows. A root column has +1 in
normalization and -1 at the named state. All variables are nonnegative. -/
def sparse (D : Listing G) (e : S → Tape) (b : R → Tape) (a : A → Tape)
    (v : R → Tape) : Tape :=
  Frame.encode (table e D.nodes) (Frame.encode (table e D.roots)
    (table (column G e b a v) D.arcs))

variable (D : Listing G)
abbrev Node := {s // s ∈ D.nodes}
abbrev Arc := {t // t ∈ D.arcs}

private def wrap : {p : S ⊕ A // ∀ s, p = .inl s → s ∈ D.nodes} → D.Node ⊕ A
  | ⟨.inl s,h⟩ => .inl ⟨s,h s rfl⟩
  | ⟨.inr a,_⟩ => .inr a

def parts (t : D.Arc) :=
  (G.parts t.val).attach.map fun p =>
    D.wrap ⟨p.val,fun _ hs => D.closed _ t.property _ (hs ▸ p.property)⟩

def erase : D.Node ⊕ A → S ⊕ A
  | .inl s => .inl s.val
  | .inr z => .inr z

theorem erase_parts (t : D.Arc) : (D.parts t).map D.erase = G.parts t.val := by
  rw [parts,List.map_map]
  refine Eq.trans (b := (G.parts t.val).attach.map Subtype.val) ?_ (List.attach_map_val (f := id) |>.trans (List.map_id _))
  apply List.map_congr_left
  rintro ⟨x,hx⟩ _
  cases x <;> rfl

theorem erase_inj : Function.Injective D.erase := by
  rintro (⟨s,hs⟩|a) (⟨u,hu⟩|b) e <;> simp [erase] at *
  all_goals assumption

/-- Semantics of the columns actually printed. -/
def grammar : Grammar D.Node D.Arc A where
  src t := ⟨_,(D.arcs_iff _).mp t.property⟩
  parts := D.parts
  root s := s.val ∈ D.roots
  height s := G.height s.val
  down t s hs := by
    apply G.down t.val s.val
    rw [← D.erase_parts t]
    exact List.mem_map_of_mem (f := D.erase) hs

theorem project {ps ts ws} (h : Derives D.grammar ps ts ws) :
    Derives G (ps.map D.erase) (ts.map Subtype.val) ws := by
  induction h with
  | nil => exact .nil
  | letter a _ ih => exact .letter a ih
  | child t _ _ ih ih' =>
    simp only [grammar,erase_parts] at ih
    simp only [List.map_cons,List.map_append]
    exact .child t.val ih ih'

private theorem follow {ps ts ws} (h : Derives G ps ts ws) (qs : List (D.Node ⊕ A))
    (e : qs.map D.erase = ps) :
    ∃ vs, Derives D.grammar qs vs ws ∧ vs.map Subtype.val = ts := by
  induction h generalizing qs with
  | nil =>
    simp at e
    subst qs
    exact ⟨[],.nil,rfl⟩
  | letter a _ ih =>
    match qs with
    | [] => contradiction
    | .inl _ :: _ => simp [erase] at e
    | .inr b :: qs =>
      simp only [List.map_cons,erase,List.cons.injEq,Sum.inr.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨vs,d,hv⟩ := ih qs e
      exact ⟨vs,.letter b d,hv⟩
  | child t _ _ ih ih' =>
    match qs with
    | [] => contradiction
    | .inr _ :: _ => simp [erase] at e
    | .inl s :: qs =>
      simp only [List.map_cons,erase,List.cons.injEq,Sum.inl.injEq] at e
      let v : D.Arc := ⟨t,(D.arcs_iff _).mpr (e.1 ▸ s.property)⟩
      obtain ⟨vs,d,hv⟩ := ih (D.parts v) (D.erase_parts v)
      obtain ⟨us,d',hu⟩ := ih' qs e.2
      have es : s = D.grammar.src v := Subtype.ext e.1
      rw [es]
      exact ⟨_,.child v d d', by rw [List.map_cons,List.map_append,hv,hu]⟩

theorem equivalent {ts ws} :
    Accepted G ts ws ↔ ∃ vs, Accepted D.grammar vs ws ∧ vs.map Subtype.val = ts := by
  constructor
  · rintro ⟨s,h,d⟩
    have hr := (D.roots_iff _).mpr h
    let u : D.Node := ⟨s,D.starts _ hr⟩
    obtain ⟨vs,d',hv⟩ := D.follow d [.inl u] rfl
    exact ⟨vs,⟨u,hr,d'⟩,hv⟩
  · rintro ⟨vs,⟨s,h,d⟩,rfl⟩
    exact ⟨s.val,(D.roots_iff _).mp h,D.project d⟩

end Listing
end IntervalSums.Adaptive.Cap
