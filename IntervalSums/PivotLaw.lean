/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotWalk
public import IntervalSums.PivotBounds
public import IntervalSums.RawMarginal
public import IntervalSums.ComparisonQuantile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From the local raw entries to the quantile bound

The constraints below concern just the LP indices. They require that a
probe of a requested position agrees with the position, that each pair
is ordered and has the prescribed marginals, and that probes can be
summed out. In particular they refer to no objective or quantile bins.
We derive the search law of each pivot conditional on a complete
transcript, then bound the total loss after averaging over seeds.
-/
namespace IntervalSums.Comparison.Pivot
open Finset Batch Anchor.Search Requests Adaptive Flow.Transcript
noncomputable section

variable {m d U R a b s : ℕ} {hU : 0 < U} {C : Type}
    {x : Requests} {B : Bins d m} {t : Seed U hU}

abbrev universeOf (P R U : ℕ) :=
  Budget.records P R (Nat.clog 2 U) (steps U)

/-- LP entries of one tree for one seed. Every pair of positions may
be read jointly with any allowed comparison record. -/
structure Raw (C : Type) (x : Requests) (R d : ℕ) (t : Seed U hU) where
  W : Flow.Table C
  zero : C
  hz : W.mass zero = 0
  single : Fin x.size → Number d → Budget.Entry x.size R (steps U) → C
  pair : Fin x.size → Fin x.size → Number d → Number d → Budget.Entry x.size R (steps U) → C
  legal : ∀ i y, Allows W (single i y) (universeOf x.size R U)
  law : ∀ i j, x.leftOf i j → Padding.PairLaw W (universeOf x.size R U)
    (single i) (single j) (pair i j)
  order : ∀ i j, x.leftOf i j → ∀ y v, ∀ r ∈ universeOf x.size R U,
    0 < W.mass (pair i j y v r) → y ≤ v
  agrees : ∀ i y, ∀ r ∈ universeOf x.size R U, 0 < W.mass (single i y r) →
    ∀ k u q v, r ((i,k),u) = some (q,v) → v = truthful t y q

structure Limits (x : Requests) (m a b s : ℕ) : Prop where
  height : x.height ≤ a
  span : m ≤ 2^a
  ends : x.ends ≤ s
  pos : 0 < s
  enough : 2^a ≤ s*2^b

variable (B : Bins d m) (H : Limits x m a b s)
    (L : Raw C x (s*(b+2)^2) d t) (z : Replies x.size (s*(b+2)^2) U)

def program (t : Seed U hU) := cut x B t H.height H.span H.ends H.pos H.enough

def observed (t : Seed U hU) (z : Replies x.size (s*(b+2)^2) U) :=
  record ((program B H t).ask (Nat.clog 2 U)) univ z

theorem permitted (t : Seed U hU) (z : Replies x.size (s*(b+2)^2) U) :
    observed B H t z ∈ Padding.family (universeOf x.size (s*(b+2)^2) U) :=
  (program B H t).covered _ _ _

def weight (i : Fin x.size) (y : Number d) :=
  L.W.mass (Padding.pack 0 (L.single i y) L.zero (observed B H t z))

theorem conditional_pair {i j : Fin x.size} (h : x.leftOf i j) :
    Nonempty (Coupling (weight B H L z i) (weight B H L z j)) :=
  ⟨Padding.coupling 0 L.hz (L.law i j h) (L.order i j h) (permitted B H t z)⟩

/-- The only probes needed for this identity are those of the selected
pivot. Arbitrary correlations with all other replies are allowed. -/
theorem conditional_search {i : Fin x.size} {y : Number d} (hp : 0 < weight B H L z i y) :
    let f := feedback x B t z
    let w := x.spanAt 0 m f i
    x.guess m f i = locate (fun j => less t (B.cut j) (truthful t y)) w.1 w.2 := by
  let f := feedback x B t z
  have ha := L.agrees i y _ (Padding.mem_family.mp (permitted B H t z)) (Padding.positive L.hz hp).2
  apply x.bin_eq f (fun k => less t (B.cut (k+1)) (truthful t y)) 0 m i
    ((program B H t).budget z)
  intro k hk j
  let w := B.cut (j+1)
  have he (u : Slot (steps U)) :
      z ((i,k),u) = truthful t y (script (Nat.clog 2 U) t w (fun v => z ((i,k),v)) u) := by
    refine ha k u _ _ ?_
    have hmem : (i,k) ∈ Budget.active (s*(b+2)^2) ((program B H t).lengths z) :=
      mem_filter.mpr ⟨mem_univ _,hk⟩
    simp only [observed,Padding.strip,record,mem_univ,if_true,Budget.Cut.ask,if_pos hmem]
    rfl
  exact (only_reads (Nat.clog 2 U) t w (scriptOracle (fun v => z ((i,k),v)))
    (truthful t y) (fun u => (he u).symm.trans (script_at (h := Nat.clog 2 U) _ (fun v => z ((i,k),v)) u).symm)).1.symm

def law : Comparison.Transcript B t x.size where
  low i := (x.spanAt 0 m (feedback x B t z) i).1
  high i := (x.spanAt 0 m (feedback x B t z) i).2
  depth i := i.val
  guess := x.guess m (feedback x B t z)
  w := weight B H L z
  pos _ _ := L.W.nonneg _
  range i := ⟨(x.span_bounds m _ i).1,(x.span_bounds m _ i).2.1⟩
  left i := by
    rcases (x.span_bounds m (feedback x B t z) i).2.2.1 with h|⟨j,hj,ho,he⟩
    · exact Or.inl h
    exact Or.inr ⟨j,x.ancestor_lt hj,he,conditional_pair B H L z ho⟩
  right i := by
    rcases (x.span_bounds m (feedback x B t z) i).2.2.2 with h|⟨j,hj,ho,he⟩
    · exact Or.inl h
    exact Or.inr ⟨j,x.ancestor_lt hj,he,conditional_pair B H L z ho⟩
  search _ _ := conditional_search B H L z

variable (tables : ∀ t : Seed U hU, Raw C x (s*(b+2)^2) d t)
    (w : Fin x.size → Number d → ℝ)

def Common : Prop := ∀ t i y, (tables t).W.mass
  ((tables t).single i y (blank _ _ _)) = w i y

theorem common (hc : Common tables w) :
    Comparison.Transcript.Common (fun t => law B H (tables t)) w := by
  intro t i y
  exact (Padding.total 0 (tables t).hz ((tables t).legal i y)
    ((program B H t).causal_ask (Nat.clog 2 U)) (program B H t).decreases
    ((program B H t).covered _)).trans (hc t i y)

theorem mean_charge {A : Type} [Fintype A] {α r : A → ℝ} {V : Number d → ℝ}
    (hd : d+10 ≤ U) (hn : x.size ≤ U) (hc : Common tables w) {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ i, ∑ y, w i y = M) (hq : Quantiles α r V x.size m B) :
    (∑ t, ∑ z, ∑ i, (law B H (tables t) z).charge α r V i) ≤
      Fintype.card (Seed U hU) * (2 * M * Grid.total α) :=
  Comparison.Transcript.mean_charge _ w hd hn (common B H tables w hc) hM ht hq

end
end IntervalSums.Comparison.Pivot
