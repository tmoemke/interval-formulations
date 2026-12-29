/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoutedSource
public import IntervalSums.VerifierFibres

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifier data from canonical rank trees and tuple counts

Different seeds need not use the same support. Only positive
occurrences are counted at the current seed. The location and
geometric identity of a marked tuple can be recorded once for the
union of all supports.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Flow Decorated
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Cell}
    {J : Type} [Fintype J] {g : J → ℝ}
    {n H E k : ℕ} {A S Y Z B : Type} [Fintype A] [Fintype S] [Fintype B]
    {P : Instance n A S Y Z} {X : Fin n → A → ℕ} {δ : ℝ} {R : Rules B}
    (turn : B → Fin (2^k)) (h : ℕ) (T : ℕ → ℝ)
    (i : Fin (perfect a).size) (M : Marks.Block)
    (v : Tuple P X δ H E R)

/-- An occurrence at a verifier, with the original source block
identified by the ancestor index of its rank interval. -/
def CanonicalSite : Prop :=
  MarkRoute.verifies turn h (rankTest a h i) v ∧
  ∃ (Y' : Flow.Tree (Tuple P X δ H E R)) (r : RankData n H) (j : ℕ),
    Y'.top = v ∧ (grammar P X δ H E R).Valid (src v) Y' ∧
    r.Canonical (Ordinary.erase (forget Y')) (src v).1.level.val j
      (src v).1.lo.val ((src v).1.hi.val+1) ∧
    (∀ b, (src v).2 = some b → turn b = Turns.memory k j) ∧
    M = r.block h (j / 2^(h-(src v).1.level.val))

variable {turn h i M v}
omit [Fintype A] [Fintype S] [Fintype B] in
theorem CanonicalSite.coordinate (L : CanonicalSite turn h i M v)
    (ht : MarkRoute.Tracks R turn) (ha : a ≤ k) :
    T (MarkRoute.cut turn h (rankTest a h i) v) =
      coords M a T ((perfect a).orderAt 0 i) := by
  obtain ⟨hv,Y',r,j,rfl,hy,hc,hm,rfl⟩ := L
  have he : (perfect a).orderAt 0 i + 1 ≤ 2^a := by
    have hu : (perfect a).orderAt 0 i < (perfect a).size :=
      (rankEquiv (perfect a) i).isLt
    have hsize := perfect_size a
    omega
  exact congrArg T (MarkRoute.verified_mark turn h ht hy hc hm ha he hv)

variable {T} {blocks : J → Marks.Block}
    {W : ∀ j, Witness (coords (blocks j) a T) D a d f (perfect a).size (g j) c}
    {hz : ∀ j, Monotone (coords (blocks j) a T)} {σ : J → Seed U hU → ℝ}
    {t : Seed U hU} {π : J → Tuple P X δ H E R}
    {name : Tuple P X δ H E R → Option (Name a D f)}
    {L : Law (Flow.Tree (Tuple P X δ H E R))}
    {ρ : Decorated.State n H E S B → ℝ} {mass : Tuple P X δ H E R → ℝ}

theorem Verifiers.of_sites (hr : (grammar P X δ H E R).Realizes L ρ mass)
    (ht : MarkRoute.Tracks R turn) (ha : a ≤ k) (hp : ∀ j, 0 ≤ σ j t)
    (hs : ∀ j, CanonicalSite turn h i (blocks j) (π j))
    (hn : ∀ j, name (π j) = some ((W j).leaf (hz j) i))
    (draw : {j // 0 < σ j t} → L.Ω)
    (hw : ∀ j, σ j.val t = L.weight (draw j))
    (hc : L.Counts (fun v => MarkRoute.verifies turn h (rankTest a h i) v ∧
        (name v).isSome) draw (fun j => π j.val)) :
    Verifiers W hz σ i t (MarkRoute.verifies turn h (rankTest a h i))
      (fun v => T (MarkRoute.cut turn h (rankTest a h i) v)) π name mass := by
  refine ⟨fun j => (hs j).1,hn,fun j => (hs j).coordinate T ht ha,?_⟩
  intro v hv hname
  have eq := hr.verifier_fibres (σ := fun j => σ j.val t) hc hw v ⟨hv,hname⟩
  refine Eq.trans ?_ eq
  rw [sum_filter, sum_filter]
  refine Eq.trans ?_ (sum_subtype (univ.filter (fun j => 0 < σ j t))
    (p := fun j => 0 < σ j t) (fun j => by simp)
    (fun j => @ite ℝ (π j = v) (Classical.propDecidable _) (σ j t) 0))
  rw [sum_filter]
  exact sum_congr rfl fun j _ => by
    rcases (hp j).eq_or_lt with h|h
    · simp [← h]
    simp [h]

end
end IntervalSums.Anchor.Subdivision.Witness
