/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandOffsets
public import IntervalSums.BandIndices
public import IntervalSums.BandPaths
public import IntervalSums.PruneAgain

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Encoding a partial descriptor without a completion

Take precisely the assignments whose paths form an admissible pruned
forest. Restricting them prunes this same forest. Store the original
request in the index field, since it determines which ancestors were
added. The offsets are listed in the original in-order traversal.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells.Naming
open Classical Finset Anchor Search Requests
noncomputable section

variable {Z : Type} {m d D : ℕ} {G : Cells Z m d} (N : G.Naming D)
    {x : Requests} (a : ℕ) {K J : Finset (Fin x.size)}

def admissible (x : Requests) : Admission x Z where
  accept K v := ∃ q : Description a (x.kept K).card D,
    forestPaths q.left q.right = pathsOf N.path K v
  down := by
    intro K J sub v h
    obtain ⟨q,hq⟩ := h
    have hu := paths_sublist N.path sub v
    rw [← hq] at hu
    have hp := q.prune_again hu
    have hh : (pathsOf N.path K (restrictNames sub v)).length = (x.kept K).card := by simp [pathsOf]
    rw [hh] at hp
    exact hp

theorem of_forest {l r : Shape} (hl : Shape.Allowed a D 0 l)
    (hr : Shape.Allowed a D 0 r) (hn : l.marks + r.marks ≤ 2^a)
    (v : x.kept K → Z) (hv : (pathsOf N.path K v).Sublist (forestPaths l r)) :
    (N.admissible a x).accept K v := by
  obtain ⟨q,hq,_,_⟩ := describe l r hl hr hn _ hv
    (show (pathsOf N.path K v).length = (x.kept K).card by simp [pathsOf])
    ⟨fun _ => ⟨0,Nat.two_pow_pos _⟩,fun _ _ _ => le_rfl⟩ (fun _ => none)
  exact ⟨q,hq⟩

abbrev Data (K : Finset (Fin x.size)) := G.Descriptor (N.admissible a x) K

def offsets (u : N.Data a K) (j : Fin (x.kept K).card) :=
  N.offset (x.orderAt 0 (inOrder K j).val) (u.val (inOrder K j)) (u.property.2.1 _)

variable (hx : x.size < 2^a)
def code (u : N.Data a K) : Description a (x.kept K).card D :=
  let q := u.property.1.choose
  { q with indices := indexCode a hx K, offsets := N.offsets a u }

theorem paths (u : N.Data a K) :
    forestPaths (N.code a hx u).left (N.code a hx u).right = pathsOf N.path K u.val :=
  u.property.1.choose_spec

theorem injective : Function.Injective (N.code a hx (K := K)) := by
  intro u v he
  have hp := N.paths a hx u
  rw [he,N.paths] at hp
  have hp' := List.ofFn_injective hp
  have ho : N.offsets a u = N.offsets a v := congrArg Description.offsets he
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨j,rfl⟩ := (inOrder K).surjective i
  exact N.recover (u.property.2.1 _) (v.property.2.1 _) (congrFun hp' j).symm (congrFun ho j)

private theorem same_indices {j k : ℕ} {p : Description a j D} {q : Description a k D}
    (h : j = k) (e : HEq p q) : HEq p.indices q.indices := by
  subst k
  rw [eq_of_heq e]

theorem request_eq {u : N.Data a K} {v : N.Data a J}
    (h : (x.kept K).card = (x.kept J).card) (e : HEq (N.code a hx u) (N.code a hx v)) :
    K = J :=
  indexCode_inj a hx h (same_indices a h e)

end
end IntervalSums.Comparison.Pivot.Band.Cells.Naming
