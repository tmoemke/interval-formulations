/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SampledVerifier
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reindexing the mass of verifying tuples by occurrences

A draw contributes its full weight once for each occurrence of a tuple.
We can use any enumeration with the correct counts on positive draws.
The canonical enumeration retains the whole subtree at each index, so
the physical verifier can still inspect the corresponding derivation.
-/
namespace IntervalSums.Flow
open Classical Finset
noncomputable section

variable {V S J : Type}

namespace Tree

/-- Preorder list with multiplicities. Equal subtrees at different
locations are distinct occurrences. -/
def subtrees : Tree V → List (Tree V)
  | .leaf t => [.leaf t]
  | .unary t x => .unary t x :: x.subtrees
  | .split t x y => .split t x y :: (x.subtrees ++ y.subtrees)

abbrev Node (x : Tree V) := Fin x.subtrees.length

def subtree (x : Tree V) (j : x.Node) : Tree V := x.subtrees.get j

def tupleAt (x : Tree V) (j : x.Node) : V := (x.subtree j).top

theorem sum_nodes (x : Tree V) (f : V → ℝ) :
    (∑ j : x.Node, f (x.tupleAt j)) = x.total f := by
  change (∑ j : Fin x.subtrees.length, (f ∘ top) (x.subtrees.get j)) = _
  rw [← List.sum_ofFn]
  change (List.ofFn ((f ∘ top) ∘ x.subtrees.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]
  induction x <;> simp [subtrees,total,top, *]

theorem count_nodes [DecidableEq V] (x : Tree V) (v : V) :
    (∑ j : x.Node with x.tupleAt j = v, (1:ℝ)) = x.count v := by
  rw [sum_filter]
  exact x.sum_nodes (fun t => if t = v then 1 else 0)

theorem valid_subtree {G : System S V} {s : S} {x : Tree V}
    (hx : G.Valid s x) (j : x.Node) :
    G.Valid (G.src (x.tupleAt j)) (x.subtree j) := by
  suffices hh : ∀ y ∈ x.subtrees, G.Valid (G.src y.top) y from
    hh _ (List.get_mem x.subtrees j)
  clear j
  induction hx with
  | leaf t he =>
    intro y hy
    simp [subtrees] at hy
    subst y
    exact .leaf t he
  | unary t he hv ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact .unary t he hv
    exact ih _ hy
  | split t he hl hr ihl ihr =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact .split t he hl hr
    exact (List.mem_append.mp hy).elim (ihl _) (ihr _)

end Tree

namespace Law
variable (L : Law (Tree V)) (test : V → Prop)

/-- The count identity is required only where the draw has positive
weight and only for the tuples of interest. -/
def Counts [Fintype J] (draw : J → L.Ω) (π : J → V) : Prop :=
  ∀ ω, 0 < L.weight ω → ∀ v, test v →
    (∑ j with draw j = ω ∧ π j = v, (1:ℝ)) = (L.draw ω).count v

abbrev Nodes := Σ ω : L.Ω, (L.draw ω).Node

abbrev Verifier := {j : L.Nodes // 0 < L.weight j.1 ∧ test ((L.draw j.1).tupleAt j.2)}

def verifierDraw (j : L.Verifier test) := j.val.1

def verifierTuple (j : L.Verifier test) := (L.draw j.val.1).tupleAt j.val.2

theorem verifier_counts : L.Counts test (L.verifierDraw test) (L.verifierTuple test) := by
  intro ω hω v hv
  let f (j : L.Nodes) := if j.1 = ω ∧ (L.draw j.1).tupleAt j.2 = v then (1:ℝ) else 0
  let p (j : L.Nodes) := 0 < L.weight j.1 ∧ test ((L.draw j.1).tupleAt j.2)
  rw [sum_filter]
  change (∑ j : Subtype p, f j.val) = _
  rw [← sum_subtype (univ.filter p) (p := p) (fun j => by simp) f,sum_filter]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single ω]
  · rw [← Tree.count_nodes,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : (L.draw ω).tupleAt j = v <;> simp [f,hω,h,hv]
  · intro u _ hu
    simp [f,hu]
  · simp

end Law

namespace System.Realizes
variable {G : System S V} [Fintype S] [Fintype V] {ρ : S → ℝ} {a : V → ℝ}
    {L : Law (Tree V)} (H : G.Realizes L ρ a)
include H

theorem verifier_fibres [Fintype J] {test : V → Prop} {draw : J → L.Ω} {π : J → V}
    {σ : J → ℝ} (hc : L.Counts test draw π) (hw : ∀ j, σ j = L.weight (draw j))
    (v : V) (hv : test v) : (∑ j with π j = v, σ j) = a v := by
  rw [← H.tuple_mass v,Law.avg,← sum_fiberwise (univ.filter (fun j => π j = v)) draw]
  refine sum_congr rfl fun ω _ => ?_
  have he : (univ.filter fun j => π j = v).filter (fun j => draw j = ω) =
      univ.filter (fun j => draw j = ω ∧ π j = v) := by
    ext j
    simp [and_comm]
  rw [he]
  have hw' (j) (hj : j ∈ univ.filter (fun j => draw j = ω ∧ π j = v)) :
      σ j = L.weight ω * 1 := by rw [hw,(mem_filter.mp hj).2.1,mul_one]
  rw [sum_congr rfl hw',← mul_sum]
  rcases (L.nonneg ω).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  rw [hc ω hp v hv]

theorem verifier_mass (test : V → Prop) (v : V) (hv : test v) :
    (∑ j with L.verifierTuple test j = v, L.weight (L.verifierDraw test j)) = a v :=
  H.verifier_fibres (L.verifier_counts test) (fun _ => rfl) v hv

theorem verifier_valid (test : V → Prop) (j : L.Verifier test) :
    G.Valid (G.src (L.verifierTuple test j)) ((L.draw j.val.1).subtree j.val.2) :=
  Tree.valid_subtree (H.supports _ j.property.1).2 j.val.2

end System.Realizes
end
end IntervalSums.Flow

namespace IntervalSums.Anchor.Subdivision.Witness.Verifiers
open Classical Finset Flow Comparison Comparison.Pivot.Band
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Cell}
    {J V S : Type} [Fintype J] [Fintype V] [Fintype S]
    {z : J → ℕ → ℝ} {g : J → ℝ}
    {W : ∀ j, Witness (z j) D a d f (perfect a).size (g j) c}
    {hz : ∀ j, Monotone (z j)} {σ : J → Seed U hU → ℝ}
    {i : Fin (perfect a).size} {t : Seed U hU} {test : V → Prop}
    {coord : V → ℝ} {π : J → V} {name : V → Option (Name a D f)}
    {G : System S V} {L : Law (Flow.Tree V)} {ρ : S → ℝ} {mass : V → ℝ}

/-- The verifier-field count is restricted to the specified source
header. Draws of zero weight need no physical witness. -/
theorem of_fibres (H : G.Realizes L ρ mass) {draw : J → L.Ω}
    (hc : L.Counts (fun v => test v ∧ (name v).isSome) draw π)
    (hw : ∀ j, σ j t = L.weight (draw j))
    (hr : ∀ j, test (π j))
    (hn : ∀ j, name (π j) = some ((W j).leaf (hz j) i))
    (hp : ∀ j, coord (π j) = z j ((perfect a).orderAt 0 i)) :
    Verifiers W hz σ i t test coord π name mass :=
  ⟨hr,hn,hp,fun v hv hs => H.verifier_fibres hc hw v ⟨hv,hs⟩⟩

end
end IntervalSums.Anchor.Subdivision.Witness.Verifiers
