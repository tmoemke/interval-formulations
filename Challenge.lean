/-
Copyright (c) 2026 Tobias Mömke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.Pi

/-!
# Approximate linear formulations for interval sums

This specification includes the formulation size bound and the lower bound.
A cut t follows t positions of the word. Each address splits a query at a
cut, clips the two scaled sums to [0,1] and applies a 1-Lipschitz score.
-/
@[expose] public section
noncomputable section

namespace IntervalSums

/-- Truncate a real number to the unit interval. -/
def clip (x : ℝ) : ℝ := min 1 (max 0 x)

/-- Clipped growth in the prefix sum from a to b, in units of s. -/
def answer (s a b : ℝ) : ℝ := clip ((b - a) / s)

/-- A score on the unit square, 1-Lipschitz for the maximum norm. -/
structure Score where
  eval : ℝ → ℝ → ℝ
  lip : ∀ {u v u' v' : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
    u' ∈ Set.Icc (0 : ℝ) 1 → v' ∈ Set.Icc (0 : ℝ) 1 →
    |eval u v - eval u' v'| ≤ max |u - u'| |v - v'|

/-- An interval between two distinct ordered cuts, with a positive scale. -/
structure Query (n : ℕ) where
  a : Fin (n+1)
  b : Fin (n+1)
  lt : a < b
  scale : ℝ
  pos : 0 < scale

/-- A query may have many addresses, with repeated cuts and different scores. -/
structure Address {n : ℕ} (I : Type) (query : I → Query n) where
  index : I
  cut : Fin (n+1)
  left : (query index).a ≤ cut
  right : cut ≤ (query index).b
  score : Score

/-- A transition predicate can disallow any letter at any layer. -/
structure Instance (n : ℕ) (A S I D : Type) where
  initial : S → Prop
  final : S → Prop
  transition : Fin n → S → A → S → Prop
  contribution : Fin n → A → ℝ
  nonneg : ∀ i a, 0 ≤ contribution i a
  query : I → Query n
  addr : D → Address I query

/-- One letter at each position. -/
abbrev Word (n : ℕ) (A : Type) := Fin n → A

namespace Instance
variable {n : ℕ} {A S I D : Type} (P : Instance n A S I D)

/-- Some path from an initial state to a final state spells the word. -/
def Accepted (x : Word n A) : Prop :=
  ∃ path : Fin (n+1) → S, P.initial (path 0) ∧ P.final (path (Fin.last n)) ∧
    ∀ i, P.transition i (path i.castSucc) (x i) (path i.succ)

/-- Total contribution in the first t positions. -/
def rank (x : Word n A) (t : Fin (n+1)) : ℝ :=
  ∑ i : Fin n, if i.val < t.val then P.contribution i (x i) else 0

/-- Apply the score to the clipped sums on either side of the address cut. -/
def atRanks (r : Fin (n+1) → ℝ) (d : D) : ℝ :=
  let z := P.addr d
  let i := P.query z.index
  z.score.eval (answer i.scale (r i.a) (r z.cut)) (answer i.scale (r z.cut) (r i.b))

/-- All address scores for a single word. -/
def value (x : Word n A) : D → ℝ := P.atRanks (P.rank x)
end Instance

open Finset Classical

section
variable {D : Type} {n : ℕ} {A S I : Type}

/-- Indicator vector of position–letter pairs in the word. -/
def letters (x : Word n A) : (Fin n × A) → ℝ :=
  fun ia => if x ia.1 = ia.2 then 1 else 0

/-- A word together with a witness of acceptance. -/
abbrev AcceptedWord (P : Instance n A S I D) := {x : Word n A // P.Accepted x}

/-- Pair the indicators and scores of the same accepted word. -/
def features (P : Instance n A S I D) (x : AcceptedWord P) :=
  (letters x.1, P.value x.1)

/-- All pairs of expectations under one distribution on accepted words. -/
def jointHull (P : Instance n A S I D) := convexHull ℝ (Set.range (features P))
end

namespace Mixed
/-- Real moment order from one to infinity, including both endpoints. -/
inductive Exponent
  | one
  | finite (p : ℝ) (hp : 1 < p)
  | infty

variable {I D E : Type} [Fintype I] [Nonempty I] [Fintype D]
    (query : D → I) (μ : I → ℝ)

/-- Maximum of a function on a nonempty finite set. -/
def maxOf {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) : ℝ :=
  univ.sup' univ_nonempty f

/-- Absolute error for addresses of query i, padded with zero. -/
def test (z : D → ℝ) (i : I) : Option D → ℝ
  | none => 0
  | some d => if query d = i then |z d| else 0

/-- Worst absolute error at query i, zero for an empty query. -/
def delta (z : D → ℝ) (i : I) := maxOf (test query z i)

/-- Weighted p-norm of a nonnegative vector, with the maximum at infinity. -/
def outer : Exponent → (I → ℝ) → ℝ
  | .one, x => ∑ i, μ i * x i
  | .infty, x => maxOf x
  | .finite p _, x => (∑ i, μ i * x i ^ p) ^ (1 / p)

/-- Weighted p-norm across queries of their worst address errors. -/
def primal (p : Exponent) (z : D → ℝ) := outer μ p (delta query z)

/-- Letter marginals agree exactly. First maximize errors within each query,
then take the weighted norm across queries. -/
def Covers (p : Exponent) (ε : ℝ) (P Q : Set (E × (D → ℝ))) : Prop :=
  ∀ e v, (e,v) ∈ P → ∃ u, (e,u) ∈ Q ∧ primal query μ p (v-u) ≤ ε

/-- Both directed inclusions up to score error ε at fixed letter marginals. -/
def Approx (p : Exponent) (ε : ℝ) (P Q : Set (E × (D → ℝ))) : Prop :=
  Covers query μ p ε P Q ∧ Covers query μ p ε Q P
end Mixed

open Mixed

namespace Signed
variable {C D : Type}

/-- Coordinate labels for the constant, auxiliary variables and outputs. -/
abbrev Fields (C D : Type) := Option (C ⊕ D)

/-- Put the constant and both vectors in a single row of coordinates. -/
def pack (t : ℝ) (w : C → ℝ) (y : D → ℝ) : Fields C D → ℝ
  | none => t
  | some (.inl c) => w c
  | some (.inr d) => y d

/-- Output coordinates for all letter indicators and all scores. -/
abbrev axes (n : ℕ) (A D : Type) := (Fin n × A) ⊕ D
end Signed

section
variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Fintype Z] (P : Instance n A S I Z)

/-- A matrix description with an inequality budget, independent of all objectives. -/
def JointLP (μ : I → ℝ) (p : Exponent) (ε B : ℝ) : Prop :=
  ∃ (C : Type) (_inst : Fintype C),
    (Fintype.card C : ℝ) ≤ B ∧
    ∃ (row : Signed.Fields C (Signed.axes n A Z) → Signed.Fields C (Signed.axes n A Z) → ℝ)
      (K : Set (((Fin n × A) → ℝ) × (Z → ℝ))),
      Approx (fun z => (P.addr z).index) μ p ε (jointHull P) K ∧
      ∀ e v, (e,v) ∈ K ↔ ∃ w : C → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, Signed.pack 1 w (Sum.elim e v) j * row i j = 0
end

namespace Lower

/-- Binary logarithm. -/
def logTwo (x : ℝ) := Real.log x / Real.log 2

/-- The smaller of the moment order and log₂(1 + n/t). -/
def beta (p : Exponent) (n : ℕ) (t : ℝ) :=
  let l := logTwo (1 + n/t)
  match p with
  | .one => min 1 l
  | .finite u _ => min u l
  | .infty => l

/-- Equal mass on each element of a finite index set. -/
def uniform (J : Type) [Fintype J] (_ : J) : ℝ := 1 / Fintype.card J

/-- Return the clipped sum on the left of the cut. -/
def firstScore : Score := ⟨fun u _ => u, fun _ _ _ _ => le_max_left ..⟩

/-- Real coordinates for the marginals of a binary word. -/
abbrev Indicators (n : ℕ) := Fin n × Bool → ℝ

namespace Endpoints
variable {D : Type}

/-- All binary words, with a single clipped count at each right endpoint. -/
def binary {m : ℕ} (q : D → Query m) : Instance m Bool Unit D D where
  initial := fun _ => True
  final := fun _ => True
  transition := fun _ _ _ _ => True
  contribution := fun _ a => if a then 1 else 0
  nonneg := by intros; split <;> simp
  query := q
  addr d := ⟨d,(q d).b,(q d).lt.le,le_rfl,firstScore⟩

/-- A vector of binary marginals paired with the interval scores. -/
abbrev Point (n : ℕ) (D : Type) := Indicators n × (D → ℝ)
end Endpoints

section
variable {V I : Type} [Add V] [SMul ℝ V]

/-- Preserve every two-point affine combination, even with negative weights. -/
def Preserves (f : V → ℝ) : Prop :=
  ∀ (x y : V) (a b : ℝ), a+b = 1 → f (a • x + b • y) = a * f x + b * f y

/-- The solution set of the free equations is closed under affine combinations. -/
def AffineDomain (Z : Set V) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ (a b : ℝ), a+b = 1 → a • x + b • y ∈ Z

/-- Only the slacks count as inequalities. Both the equations and the
projection can be arbitrary affine constraints and maps. -/
structure Formulation (V I X : Type) [Add V] [SMul ℝ V] [Add X] [SMul ℝ X] where
  equations : Set V
  domain : AffineDomain equations
  slack : I → V → ℝ
  affine : ∀ i, Preserves (slack i)
  report : V → X
  proj : ∀ x y (a b : ℝ), a+b = 1 → report (a • x + b • y) = a • report x + b • report y

namespace Formulation
variable {X : Type} [Add X] [SMul ℝ X] (L : Formulation V I X)

/-- Simultaneous solutions of the equations and nonnegative slack conditions. -/
def feasible : Set V := {x | x ∈ L.equations ∧ ∀ i, 0 ≤ L.slack i x}

/-- Reported output vectors of feasible points. -/
def image : Set X := L.report '' L.feasible
end Formulation
end

open Endpoints

/-- At most n counts with distinct left endpoints force at least r inequalities. -/
def DistinctHard (p : Exponent) (n : ℕ) (ε r : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (q : D → Query n),
    Fintype.card D ≤ n ∧ Function.Injective (fun d => (q d).a) ∧
    (∀ i, ∃ s : ℕ, 0 < s ∧ (q i).scale = s) ∧
    ∀ (V I : Type) [Add V] [SMul ℝ V] [Fintype I] (L : Formulation V I (Endpoints.Point n D)),
      Approx id (uniform D) p ε (jointHull (binary q)) L.image → r ≤ Fintype.card I
end Lower

open Lower

namespace Palomar

/-- Theorem 1 (size). One system works for the entire joint hull. -/
theorem upper :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      JointLP P μ p ε
        ((2:ℝ) ^ (C * (Q * logTwo (2 + min (beta p n Q) Q))) * (N:ℝ)^C) :=
  by sorry

/-- Theorem 3. Even binary counts with distinct left endpoints can require this many inequalities. -/
theorem lower :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (p : Exponent) (n : ℕ) (ε : ℝ), 0 < ε →
        let t := min (n:ℝ) (1/ε)
        t₀ ≤ t → DistinctHard p n ε ((2:ℝ) ^ (c * t * logTwo (2 + beta p n t))) :=
  by sorry
end Palomar
end IntervalSums
end
end
