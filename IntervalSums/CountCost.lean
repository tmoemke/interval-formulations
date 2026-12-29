/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceTest
public import IntervalSums.Transfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted comparison error at terminal tuples

Fix a source header and its incidence list. The local raw tables are
indexed by occurrences of this header at source tuples. For every
incidence use a terminal pair of counts at the source resolution.
The route from each threshold test can be different.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Flow Decorated Labels Flow.Transcript
noncomputable section

variable {B : Type} {k : ℕ} (turn : B → Fin (2^k)) {W : Rules B}
    {n H E : ℕ} {A S Y Z : Type} [Fintype S] [Fintype A] [Fintype B]
    {P : Instance n A S Y Z} {X : Fin n → A → ℕ} {δ : ℝ} (h a : ℕ)
    (ρ : Decorated.State n H E S B → ℝ) (mass : Tuple P X δ H E W → ℝ)
    (F : ℕ → Tuple P X δ H E W → ℝ)

/-- The laws can be unnormalized. For a tuple outside the pattern
the terminal law may have zero mass. -/
structure TerminalPair (Q C J : Type) [Fintype J] where
  cut : Fin (n+1)
  stop : ℕ
  below : stop ≤ h
  q : J → ℕ
  raw : J
  proxy : J
  distinct : raw ≠ proxy
  resolution : q raw = 2^a
  equal : q raw = q proxy
  R : Multi.Experiment Q C
  T : Multi.Thresholds R.ord q
  w : Tuple P X δ H E W → C → ℝ
  V : Tuple P X δ H E W → Law (Label q)
  support : ∀ t, mass t = 0 → ∀ u, w t u = 0
  joint : ∀ t, TargetRoute.visit cut stop (src t) → R.Realizes (w t) T (V t)
  balance : ∀ s, TargetRoute.active cut h stop s → ∀ r ∈ Ico 1 (q raw), ∀ u,
    Conserved (grammar P X δ H E W) s (fun t => w t (R.code (Multi.pairKeys T raw proxy r) u))
  reaches : ∀ r ∈ Ico 1 (q raw), Reaches turn cut h (F r)
    (fun t => R.mean (w t) (Multi.pairKeys T raw proxy r)
      (fun y => |Multi.probe T raw r y - Multi.probe T proxy r y|))

variable {turn h a ρ mass F} {Q C J : Type} [Fintype J]
    (M : TerminalPair turn h a mass F Q C J)

def TerminalPair.error :=
  ∑ t with TargetRoute.visit M.cut M.stop (src t), (M.V t).avg (fun x =>
    |((x M.raw).val : ℝ) - (x M.proxy).val|)

theorem TerminalPair.bound (ht : MarkRoute.Tracks W turn)
    (ha : (grammar P X δ H E W).Feasible ρ mass) (hn : ∀ r t, 0 ≤ F r t) :
    M.error ≤ ∑ t with MarkRoute.source h (src t), ∑ r ∈ Ico 1 (2^a), F r t := by
  have H := terminal_to_source M.R M.w M.T M.V ht M.below ha M.support M.joint
    M.distinct M.equal M.balance F (fun r _ => hn r) M.reaches
  conv_rhs => rw [← M.resolution]
  exact H

namespace Full

variable {D d f U : ℕ} {hU : 0 < U} {c : Anchor.Cell} {R I O : Type}
    [Fintype I] [Fintype O] (α r : I → ℝ)
    (u : O → Full a D d f c) (L : ∀ j, Tables (u j) R U hU)
    (atTuple : O → Tuple P X δ H E W)

def atSource (t : Seed U hU) (i : I) (ν : ℕ) (v : Tuple P X δ H E W) :=
  ∑ j with atTuple j = v, testMass (u j) α r (L j) t i ν

omit [Fintype S] [Fintype A] [Fintype B] in
theorem atSource_nonneg (t : Seed U hU) (i : I) (ν : ℕ) (v : Tuple P X δ H E W) :
    0 ≤ atSource α r u L atTuple t i ν v :=
  sum_nonneg fun j _ => testMass_nonneg (u j) α r (L j) t i ν

variable (root : Seed U hU → Decorated.State n H E S B → ℝ)
    (μ : Seed U hU → Tuple P X δ H E W → ℝ)
    (pairs : ∀ t i, TerminalPair turn h a (μ t) (atSource α r u L atTuple t i) Q C J)

/-- No independence between the raw counts and the proxies is used.
The comparison charge is independent of the number of ranks, tuples,
terminal depths and possible routes. -/
theorem terminal_charge (track : MarkRoute.Tracks W turn)
    (flow : ∀ t, (grammar P X δ H E W).Feasible (root t) (μ t))
    (hl : ∀ j, MarkRoute.source h (src (atTuple j)))
    (he : ∀ j, InBounds (u j)) (hd : d+10 ≤ U) (hn : D^4 ≤ U)
    (w : O → Fin (perfect a).size → Number d → ℝ) (σ : O → ℝ)
    (hw : ∀ j t i y, (L j t).W.mass ((L j t).single i y (blank _ _ _)) = w j i y)
    (hp : ∀ j, 0 ≤ σ j) (ht : ∀ j i, ∑ y, w j i y = σ j) :
    (∑ t, ∑ i, |α i| * (pairs t i).error) ≤
      Fintype.card (Seed U hU) * (2 * (∑ j, σ j) * Grid.total α) := by
  apply tests_charge α r u L w σ he hd hn hw hp ht
  intro t i
  refine ((pairs t i).bound track (flow t) (atSource_nonneg α r u L atTuple t i)).trans_eq ?_
  rw [sum_comm, sum_comm (s := (univ : Finset O))]
  exact sum_congr rfl fun ν _ =>
    sum_fiberwise_of_maps_to (g := atTuple) (fun j _ => mem_filter.mpr ⟨mem_univ _,hl j⟩)
      (fun j => testMass (u j) α r (L j) t i ν)

end Full
end
end IntervalSums.Comparison.Pivot.Band
