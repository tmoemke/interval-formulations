/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalReportPath
public import IntervalSums.GramLegalMarkStartCut

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Confirming a source report against the projected coordinates

The tuple that verifies a threshold determines the mark as a physical
cut. The report at the start of the search therefore contains the
projected mark. A different verifier may establish this for each pivot.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Decorated RankData Direct
  Comparison.Pivot.Band Anchor.Subdivision.Witness Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

namespace PacketExperiment

variable (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "site" => legalPlacement P V μ hμ mode hn m
local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (TurnRead.base P V k)
local notation "D₀" => heights P V μ hμ mode

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "op" => e.withScan.withKeys
local notation "plan" => (op).plan
local notation "v₀" => (plan).proj.tuple
local notation "seed₀" => (op).seedAt
local notation "R₀" => projectedRanks (plan).proj

theorem readMark_contains (hk : m ≤ k) {x : Flow.Tree (plan).T}
    (hx : (plan).system.Accepted x) (hw : Witnessed (plan).draws x)
    (h : ℕ) (c : Fin 16) (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size)
    {t : (plan).T} (ht : 0 < x.count t)
    (hv : verifies id h (rankTest (m-d.val/2) h i) (v₀ t))
    {u : PacketPlan.VerifierName M d} (he : e.readMark t h c d i = some u) :
    Tally.contains u.2.1 (Anchor.Subdivision.coords
      ((R₀ x).block h ((R₀ x).index h (src (v₀ t)).1.lo)) (m-d.val/2) ((D₀).T h)
      ((perfect (m-d.val/2)).orderAt 0 i)) := by
  obtain ⟨ξ,hξ⟩ := (op).origin hw ht
  let ω : Ω := ⟨_,(plan).proj.accepted hx⟩
  have hr (a) : (R₀ x).r a = TurnRead.rank ω.val a := by
    rw [projectedRanks,dif_pos ((plan).proj.accepted hx)]
    rfl
  rw [e.readMark_eq hξ,reportAt,report] at he
  dsimp only at he
  split at he
  · rename_i hen
    cases Option.some.inj he
    exact e.downName_projected (v₀ t) (seed₀ t) _ ξ rfl hξ.choose h c d hen i hv hk
      (R₀ x) (ω := ω) (Flow.Tree.positive_map _ ht) hr
  contradiction

theorem readMark_checked (hk : m ≤ k) {x : Flow.Tree (plan).T}
    (hx : (plan).system.Accepted x) (hw : Witnessed (plan).draws x)
    (h : Fin (V.H+1)) (c : Fin 16) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size)
    {p : (plan).T} (hp : 0 < x.count p) (hl : (src (v₀ p)).2 ≠ none)
    (hu : level P V (v₀ p) = h.val)
    {u : PacketPlan.VerifierName M d} (he : e.readMark p h.val c d i = some u) :
    Tally.contains u.2.1 (Anchor.Subdivision.coords
      ((R₀ x).block h.val ((R₀ x).index h.val (src (v₀ p)).1.lo)) (m-d.val/2) ((D₀).T h.val)
      ((perfect (m-d.val/2)).orderAt 0 i)) := by
  obtain ⟨t,ht,hv,hz⟩ := (plan).verifier_exists hx h d i ((R₀ x).index_mem _ (src (v₀ p)).1.lo)
  have he' := (e.readMark_owner hx hw h c d i hp hl hu ht hv hz).trans he
  rw [← hz]
  exact e.readMark_contains hk hx hw _ _ d i ht hv he'

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
