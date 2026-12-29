/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretData
public import IntervalSums.TurnInstallation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical installation over all legal derivations

The tuple fixes the cuts. A labelled occurrence identifies a node of
the rank tree decoded from the derivation. Tuples without a labelled
occurrence have no physical sources. The placement depends on neither
the verification policy nor the search policy.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [DecidableEq (Choice P V k)]

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)

def labelled (v : Tuple) (ω : Ω) : Prop :=
  0 < ω.val.count v ∧ (Decorated.src v).2 ≠ none

theorem legal_realize (m : ℕ) (v : Tuple) (ω : Ω) (hv : labelled P V v ω) :
    ∃ r : Node P V v m, r.X = legalRanks P V ω := by
  obtain ⟨T,j,hc,ho,hs⟩ := Decorated.canonical_occurrence (R := legalRanks P V ω)
    (y := ω.val) ω.property (fun _ => rfl) hv.1 hv.2
  have hh : (cuts P V v).Correct (legalRanks P V ω) m (Decorated.src v).1.level.val j := by
    rw [cuts,hs]
    exact hc.correct ho m
  exact ⟨⟨_,j,hc.occupied.mpr ho,hh⟩,rfl⟩

def legalNode (m : ℕ) (v : Tuple) (ω : Ω) : Option (Node P V v m) :=
  if h : labelled P V v ω then some (legal_realize P V m v ω h).choose else none

theorem legal_selected (m : ℕ) (v : Tuple) (ω : Ω) (hv : labelled P V v ω) :
    ∃ r, legalNode P V m v ω = some r ∧ r.X = legalRanks P V ω :=
  ⟨_,dif_pos hv,(legal_realize P V m v ω hv).choose_spec⟩

theorem legal_exact (m : ℕ) (v : Tuple) (ω : Ω) (r : Node P V v m)
    (hr : legalNode P V m v ω = some r) : r.X = legalRanks P V ω := by
  unfold legalNode at hr
  split at hr
  · next hv =>
    cases Option.some.inj hr
    exact (legal_realize P V m v ω hv).choose_spec
  contradiction

theorem legal_memory {m : ℕ} (v : Tuple) (ω : Ω) (hv : labelled P V v ω)
    (r : Node P V v m) (hX : r.X = legalRanks P V ω) :
    (Decorated.src v).2 = some (Turns.memory k r.x) := by
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hv.2
  have he : ∀ t, r.X.r t = rank ω.val t := fun t => by rw [hX]; rfl
  exact hb.trans (congrArg some
    (occupied_memory_cuts ω.property hv.1 hb he r.occ r.cuts rfl))

variable (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (mode : EndpointMode) (hn : 0 < n) (m M : ℕ)

def legalPlacement (v : Tuple) : Placement n m 16 Ω :=
  Cuts.placement (legalNode P V m v) (heights P V μ hμ mode) hn

variable (verify : ∀ (v : Choice P V k) (w : Key n m M), (routing P V v w).Y → Policy)
    (search : ∀ (v : Choice P V k) (_ : Key n m M),
      Reserved (distances P V m v) (level P V v) → Bool → Policy)

def legalInstall : Installation n m M (ExpandedPositions.width 16 m) 16 Ω Tuple :=
  Placement.install (legalPlacement P V μ hμ mode hn m)
    (fun v w => routing P V v w) (fun _ _ _ => .blank) (distances P V m) (level P V) verify search

end
end IntervalSums.TurnRead.Physical.Build.Closed
