/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotPrune
public import IntervalSums.SparseFlow
public import IntervalSums.PivotWalk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One pivot tree on an arbitrary acyclic system

States retain selected marks and their ancestors. A tuple may also read
additional marks. All of these choices may be made after the masses are
fixed. The upper bound counts s selected marks before taking the closure,
independently of the total number of pivots in other branches.
-/
namespace IntervalSums.Comparison.Pivot
open Finset Batch Anchor.Search Requests Flow Flow.System
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests}

structure Scale (x : Requests) (m a b s : ℕ) : Prop where
  height : x.height ≤ a
  span : m ≤ 2^a
  pos : 0 < s
  enough : 2^a ≤ s*2^b

variable (B : Bins d m) (t : Seed U hU) (F : Scale x m a b s)

abbrev picks (s b : ℕ) := s*(b+2)
abbrev walks (s b : ℕ) := s*(b+2)^2

def retain (K : Finset (Fin x.size)) (hK : K.card ≤ s) :
    Budget.Cut x.size (s*(b+2)^2) (prime U hU) (steps U) d where
  before := x.before
  rank := x.rank
  decrease := x.before_lt
  tapes _ := t
  choose z i := B.cut (x.midpoint 0 m (feedback x B t z) i + 1)
  earlier := by
    intro i z w he
    rw [x.midpoint_past 0 m _ (feedback x B t w) i
      (fun j hj => feedback_congr x B t j (he j hj))]
  lengths z := x.selected 0 m K (feedback x B t z)
  budget z := x.selected_bound K _ F.height (Nat.zero_le m)
    (by simpa using F.span) hK F.pos F.enough
  past := by
    intro i z w he
    exact x.selected_past _ _ _ _ _ i.1 (fun j hj r =>
      feedback_congr x B t (j,r) (he (j,r) (Or.inl hj)))

theorem thin (K : Finset (Fin x.size)) (hK : K.card ≤ s) :
    (retain B t F K hK).Thin (picks s b) := by
  intro z
  apply le_trans _ (x.kept_bound K F.height hK F.pos F.enough)
  apply card_le_card
  intro i hi
  by_contra hn
  simpa [retain,selected,hn] using (mem_filter.mp hi).2

theorem closed (K L : Finset (Fin x.size)) (hK : K.card ≤ s) :
    (retain B t F K hK).Kept (x.kept L ×ˢ univ) := by
  intro i hi j hj
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  have he := (mem_product.mp hi).1
  rcases hj with hj|⟨hj,_⟩
  · exact x.kept_closed L _ he _ hj
  rwa [hj]

theorem pivots_le (x : Requests) : x.size + 1 ≤ 2^x.height := by
  induction x with
  | empty => simp [size,Requests.height]
  | pivot _ u v hu hv =>
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left u.height v.height)
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right u.height v.height)
    rw [size,Requests.height,pow_succ]
    omega

variable {S J C : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    {G : System S J}

structure Selection (G : System S J) (x : Requests) (s : ℕ) where
  edge : S → Finset (Fin x.size)
  node : J → Finset (Fin x.size)
  edges : ∀ i, (edge i).card ≤ s
  nodes : ∀ j, (node j).card ≤ s
  port : ∀ j p i, G.port j p = some i → x.kept (edge i) ⊆ x.kept (node j)

variable (K : Selection G x s)

def names (b : ℕ) (i : S) : Finset (Budget.Name x.size (walks s b)) :=
  x.kept (K.edge i) ×ˢ univ

def scheme : Budget.Scheme G (names K b) (prime U hU) (steps U) d where
  edge i := retain B t F (K.edge i) (K.edges i)
  node j := retain B t F (K.node j) (K.nodes j)
  keepEdge i := closed B t F _ _ (K.edges i)
  keepNode j p i _ := closed B t F _ _ (K.nodes j)
  shared := by
    intro j p i hi r hr
    refine ⟨rfl,fun z => ⟨rfl,?_⟩⟩
    have hu := (mem_product.mp hr).1
    exact (x.shared (K.port j p i hi) (Subset.refl _) 0 m
      (feedback x B t z) _ (fun _ _ _ => rfl) r.1 hu).1

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] in
theorem scheme_thin : (scheme B t F K).Thin (picks s b) :=
  ⟨fun j => thin B t F _ (K.nodes j),fun i => thin B t F _ (K.edges i)⟩

open Flow.Transcript

/-- After fixing the LP, choose any family of at most s marks per
tuple and edge, subject to availability and inclusion at the ports.
The root masses and the expected counts of the ordinary tuples are
unchanged when we forget the additional transcripts. -/
theorem lift_selected {W : Table C} {ρ : S → ℝ}
    (all : S → Finset (Budget.Name x.size (walks s b)))
    (entry : J → Budget.Entry x.size (walks s b) (steps U) → C) (zero : C)
    (r : Equations G W (Budget.limited (picks s b) (Nat.clog 2 U) all entry zero) ρ)
    (sub : ∀ i, names K b i ⊆ all i) :
    let v := picks s b
    let R := walks s b
    let h := Nat.clog 2 U
    let plan := Budget.narrow h entry zero (scheme B t F K) (scheme_thin B t F K)
    (Budget.limited v h all entry zero).allowed.card ≤
      2^(v*(b+3) + R + (36*steps U+11) * R) ∧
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
    (scheme B t F K) (scheme_thin B t F K)

end
end IntervalSums.Comparison.Pivot
