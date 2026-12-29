/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TurnRead
public import IntervalSums.SignedAnchor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift bounds from a decorated interval grammar

An enlarged tree projects to an interval tree carrying recent turns.
The signed sampler preserves every test of the suffix at the block
containing the selected cut. No extra shift rows are needed for the
two anchors of each query.
-/
namespace IntervalSums.TurnRead
open Classical Decorated Flow Flow.System Signed Signed.ShiftRows
noncomputable section

set_option synthInstance.maxSize 2048

variable {B A S I Z Ω U T : Type} {K k n H h D : ℕ} {W : Rules B}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {turn : B → Fin (2^k)}
    [Fintype Ω] (p : Ω → ℝ) (a : Ω → Fin (n+1) → ℕ)
    (t : Fin (n+1))

section Enlarged
variable [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    {G : System U T} {ρ : U → ℝ} (q : Projection G (grammar P X δ H D W))
    (L : Ω × Fin (2^H) → Law (Flow.Tree T))

omit [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T] in
/-- The enlarged tuple needs only its projected incoming decoration
and its ordinary interval. The test works at all cuts, also at height zero. -/
theorem projected_read (hw : Carries W turn) (hk : K ≤ k) (hh : h ≤ H+1)
    {x : Flow.Tree T} (hx : G.Accepted x) (g : Fin (2^K) → ℝ) :
    x.total (fun u => observe (localRead turn h t.val g) (q.tuple u)) =
      g (Turns.memory K (rank (x.map q.tuple) t / 2^h)) :=
  (x.map_total q.tuple _).symm.trans (read turn t g hw hk hh (q.accepted hx))

theorem projected (hw : Carries W turn) (hk : K ≤ k) (hh : h ≤ H+1)
    (hp : ∑ ω, p ω = 1) (hn : ∀ z, (L z).Normal)
    (hs : ∀ z, (L z).Supports G.Accepted)
    (ht : ∀ z, (L z).Supports (fun x =>
      ∀ i, rank (x.map q.tuple) i = a z.1 i + z.2.val))
    (F : G.Feasible ρ (signedTuples p (fun ω =>
      Law.mix (weights H ω) (nonneg H ω) (fun i => L (ω,i))))) :
    ShiftInequalities (spread (weights H) p) (center (fun ω => a ω t)) H h K ∧
    ShiftInequalities F.law.weight (fun i => rank ((F.law.draw i).map q.tuple) t) H h K := by
  refine ShiftRows.canonical p (fun ω => a ω t) L hn F (fun x => rank (x.map q.tuple) t)
    (fun g u => observe (localRead turn h t.val g) (q.tuple u)) hp
    (fun _ hx => projected_read t q hw hk hh hx) ?_
  intro z j hj g
  rw [projected_read t q hw hk hh (hs z j hj),ht z j hj]
  rfl

end Enlarged

variable [Fintype A] [Fintype S] [Fintype B] {ρ : State n H D S B → ℝ}
    (L : Ω × Fin (2^H) → Law (Flow.Tree (Tuple P X δ H D W)))

theorem canonical (hw : Carries W turn) (hk : K ≤ k) (hh : h ≤ H+1)
    (hp : ∑ ω, p ω = 1) (hn : ∀ z, (L z).Normal)
    (hs : ∀ z, (L z).Supports (grammar P X δ H D W).Accepted)
    (ht : ∀ z, (L z).Supports (fun x => ∀ i, rank x i = a z.1 i + z.2.val))
    (F : (grammar P X δ H D W).Feasible ρ (signedTuples p (fun ω =>
      Law.mix (weights H ω) (nonneg H ω) (fun i => L (ω,i))))) :
    ShiftInequalities (spread (weights H) p) (center (fun ω => a ω t)) H h K ∧
    ShiftInequalities F.law.weight (fun i => rank (F.law.draw i) t) H h K := by
  refine ShiftRows.canonical p (fun ω => a ω t) L hn F (fun x => rank x t)
    (fun g => observe (localRead turn h t.val g)) hp (fun _ hx g => read turn t g hw hk hh hx) ?_
  intro z j hj g
  rw [read turn t g hw hk hh (hs z j hj),ht z j hj]
  rfl

end
end IntervalSums.TurnRead
