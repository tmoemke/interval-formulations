/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CataloguePlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift inequalities for every physical cut in a plan

We only know that the law made from local choices projects to the
correct additive totals. This is enough for the turn test at any cut.
In particular, we do not need to condition a sample on the entire
truthful shifted tree.
-/
namespace IntervalSums.Upper.NamedKey.Layout.Edges
open Classical Finset Flow Flow.System Signed Signed.ShiftRows TurnRead Decorated
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r e H d k : ℕ} {S A I D J B U T : Type}
    {X : Instance n A S I D} {Z : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    [Fintype A] [Fintype S] [Fintype B] [DecidableEq B] [Fintype U] [Fintype T]
    [DecidableEq U] [DecidableEq T]
    {L : Layout n m P r e (AcceptedWord X × Fin (2^H)) J}
    {x : AcceptedWord X × Fin (2^H) → Flow.Tree (Tuple X Z δ H d W)}
    {C : Tuple X Z δ H d W → L.Choices T}
    {G : System U T} {q : Projection G (grammar X Z δ H d W)}
    (E : Edges q x C)

def mixed (ω : AcceptedWord X) :=
  Law.mix (weights H ω) (nonneg H ω) (fun i => (E.feasible (ω,i)).law)

theorem shifts {ρ : U → ℝ} {turn : B → Fin (2^k)} (hw : Carries W turn)
    (s : AcceptedWord X → ℝ) (hs : ∑ ω, s ω = 1)
    (F : G.Feasible ρ (signedTuples s E.mixed))
    (t : Fin (n+1)) (a : AcceptedWord X → ℕ) (ha : ∀ z, rank (x z) t = center a z)
    {K h : ℕ} (hk : K ≤ k) (hh : h ≤ H+1) :
    ShiftInequalities (spread (weights H) s) (center a) H h K ∧
    ShiftInequalities F.law.weight
      (fun i => rank ((F.law.draw i).map q.tuple) t) H h K := by
  refine of_matching_turns s a F.law (fun y => rank (y.map q.tuple) t) hs ?_
  intro g
  let f : Tuple X Z δ H d W → ℝ := observe (localRead turn h t.val g)
  have he (z) : (E.feasible z).law.avg (Flow.Tree.total (f ∘ q.tuple)) =
      g (Turns.memory K (center a z / 2^h)) := by
    rw [E.project,← ha]
    exact TurnRead.read turn t g hw hk hh (E.valid z)
  rw [F.law.avg_congr (g := Flow.Tree.total (f ∘ q.tuple))
    (fun j hj => (projected_read t q hw hk hh (F.supports j hj) g).symm),
    F.avg_total,signed_total,spread_eval]
  simp only [mixed,Law.mix_avg,he,eval,average]

end
end IntervalSums.Upper.NamedKey.Layout.Edges
