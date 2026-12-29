/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandRestriction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Attaching verification transcripts to the ordinary flow

The descriptor of each retained verification pivot is ordinary state
data. It gives the same rule in every incident tuple. All other rules
may vary. This suffices to realize the enlarged flow on trees while
preserving the mass of each ordinary tuple.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Batch Anchor.Search Requests Flow Flow.System
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests}
    {S J C : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    {G : System S J}

structure Rules (K : Selection G x s) (d : ℕ) where
  node : J → Fin x.size → Rule d
  edge : S → Fin x.size → Rule d
  port : ∀ j p i, G.port j p = some i → ∀ r ∈ x.kept (K.edge i), node j r = edge i r

variable (t : Seed U hU) (F : Scale x m a b s) (K : Selection G x s) (R : Rules K d)

def scheme : Budget.Scheme G (names K b) (prime U hU) (steps U) d where
  edge i := search (R.edge i) t F (K.edge i) (K.edges i)
  node j := search (R.node j) t F (K.node j) (K.nodes j)
  keepEdge i := closed (R.edge i) t F _ _ (K.edges i)
  keepNode j p i _ := closed (R.node j) t F _ _ (K.nodes j)
  shared := by
    intro j p i hi r hr
    refine ⟨rfl,fun z => ?_⟩
    have hu := (mem_product.mp hr).1
    have h := x.shared (K.port j p i hi) (Subset.refl _) 0 m
      (feed x (R.node j) t z) (feed x (R.edge i) t z)
      (fun l hl v => feed_eq (x := x) (R.node j) t (l,v) (R.port j p i hi l hl)
        (fun _ => rfl)) r.1 hu
    refine ⟨?_,h.1⟩
    simp only [search,R.port j p i hi r.1 hu,h.2.1 r.2]

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] in
theorem scheme_thin : (scheme t F K R).Thin (picks s b) :=
  ⟨fun j => thin (R.node j) t F _ (K.nodes j),fun i => thin (R.edge i) t F _ (K.edges i)⟩

open Flow.Transcript

theorem lift_selected {W : Table C} {ρ : S → ℝ}
    (all : S → Finset (Budget.Name x.size (walks s b)))
    (entry : J → Budget.Entry x.size (walks s b) (steps U) → C) (zero : C)
    (r : Equations G W (Budget.limited (picks s b) (Nat.clog 2 U) all entry zero) ρ)
    (sub : ∀ i, names K b i ⊆ all i) :
    let v := picks s b
    let count := walks s b
    let h := Nat.clog 2 U
    let plan := Budget.narrow h entry zero (scheme t F K R) (scheme_thin t F K R)
    (Budget.limited v h all entry zero).allowed.card ≤
      2^(v*(b+3) + count + (36*steps U+11) * count) ∧
    ∃ L, (expand G (views G (Budget.limited v h (names K b) entry zero))).Realizes L
        (Choice.initial ρ) (fun z => W.mass (full plan.plan z)) ∧
      G.Realizes (L.map (Flow.Tree.map Prod.fst)) ρ
        (fun j => W.mass (entry j (blank _ _ _))) := by
  have hn := pivots_le x
  have hp : x.size ≤ picks s b * 2^b := by
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) F.height
    have he : s ≤ picks s b := Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans (by omega : x.size ≤ 2^a)
      (F.enough.trans (Nat.mul_le_mul_right _ he))
  exact Budget.sparse_lift (Nat.clog 2 U) entry zero hp r sub
    (scheme t F K R) (scheme_thin t F K R)

end
end IntervalSums.Comparison.Pivot.Band
