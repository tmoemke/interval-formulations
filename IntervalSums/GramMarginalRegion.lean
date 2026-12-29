/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramMarginals

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Equality of the two projections to letter marginals

One inclusion follows from score accuracy on the joint hull. In the
opposite direction we use only the ordinary tuple counts.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Flow Signed Signed.Gram Mixed

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {n k K : ℕ} {S A I Z C : Type} [Fintype I] [Nonempty I]
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [Fintype (Legal (base P V k))] [DecidableEq (Choice P V k)]
    [Fintype (Choice P V k)] [Fintype (Grammar.Nodes n V.H (Scale.digits ε) k S)]
    [DecidableEq (Grammar.Nodes n V.H (Scale.digits ε) k S)]
    [DecidablePred (base P V k).root] [Fintype C] [DecidableEq C]
    [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]
    (X : C → Test (Choice P V k)) (Y : Z → Test (Choice P V k))
    {μ : I → ℝ} {p : Exponent}

set_option quotPrecheck false
local notation "R" => ({q : (Fin n × A → ℝ) × (Z → ℝ) | Grammar.feasible X Y K q.1 q.2})

theorem projection_eq (hk : K ≤ k) (hc : Counts P V X)
    (hi : Covers (fun z => (P.addr z).index) μ p ε (jointHull P) R) :
    Prod.fst '' R = Prod.fst '' jointHull P := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨e,v⟩,hv,rfl⟩
    obtain ⟨u,hu⟩ := marginals P V X Y hk hc e v
      ((Grammar.program_correct (V := V) X Y K e v).mpr hv)
    exact ⟨(e,u),hu,rfl⟩
  rintro _ ⟨⟨e,v⟩,hv,rfl⟩
  obtain ⟨u,hu,_⟩ := hi e v hv
  exact ⟨(e,u),hu,rfl⟩

end IntervalSums.TurnRead.Physical.Build
