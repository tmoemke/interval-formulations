/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalReport
public import IntervalSums.GramLegalDownJoin
public import IntervalSums.GramLegalScan
public import IntervalSums.GramLegalVerifierTerminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verification path to the owner

A private report depends only on the tuple. Follow the cut of the
verifying tuple to its unique owner at the starting height. As long as
the threshold is still pending, every step preserves the report.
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

def readMark (t : (plan).T) (h : ℕ) (c : Fin 16) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) : Option (PacketPlan.VerifierName M d) :=
  if hw : ∃ ξ, (op).Origin t ξ then
    e.reportAt (v₀ t) (seed₀ t) ((book).pick hw.choose (v₀ t) (seed₀ t)) h c d i
  else none

theorem readMark_eq {t : (plan).T} {ξ : Ω} (ht : (op).Origin t ξ)
    (h : ℕ) (c : Fin 16) (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size) :
    e.readMark t h c d i =
      e.reportAt (v₀ t) (seed₀ t) ((book).pick ξ (v₀ t) (seed₀ t)) h c d i := by
  have hw : ∃ z, (op).Origin t z := ⟨ξ,ht⟩
  rw [readMark,dif_pos hw,e.same_pick hw.choose_spec ht]

theorem readMark_path {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x)
    (hw : Witnessed (plan).draws x) (h : Fin (V.H+1)) (c : Fin 16) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) {p : (plan).T} (hp : 0 < x.count p)
    {z : Fin (n+1)} (ho : Tally.owns (v₀ p) h.val z)
    {t : (plan).T} (ht : 0 < x.count t) (hs : Tally.owns (v₀ t) (level P V (v₀ t)) z)
    (hc : source h.val (src (v₀ t)) ∨ active id h.val (rankTest (m-d.val/2) h.val i) (src (v₀ t))) :
    e.readMark t h.val c d i = e.readMark p h.val c d i := by
  let ω : Ω := ⟨_,(plan).proj.accepted hx⟩
  have occ (r) (hr : 0 < x.count r) : 0 < ω.val.count (v₀ r) := Flow.Tree.positive_map _ hr
  generalize he : h.val - level P V (v₀ t) = l
  induction l using Nat.strong_induction_on generalizing t with
  | ind l ih =>
    rcases hc with hsrc|ha
    · have eq : level P V (v₀ t) = h.val := hsrc.1
      rw [eq] at hs
      rw [e.withScan.owner_unique hx ht hp hs ho]
    have hl : level P V (v₀ t) < h.val := ha.choose_spec.2.1
    obtain ⟨q,hq,⟨j,hj⟩,child,hoq⟩ := e.withScan.parent_exists hx ht hs.1 (hl.trans h.isLt)
    have hqz := hs.ascend (ω := ω) (occ t ht) (occ q hq) hoq
    have hu := hoq.2.1
    rw [← hu] at hqz
    have hi := ih (h.val - level P V (v₀ q)) (by omega) hq hqz (Tally.carry_parent child ha) rfl
    refine Eq.trans ?_ hi
    obtain ⟨ν,hν⟩ := (op).origin hw ht
    obtain ⟨ξ,hξ⟩ := (op).origin hw hq
    rw [e.readMark_eq hν,e.readMark_eq hξ,((op).joined hξ hν j hj).1]
    exact (op).report_step ((op).joined_down_edge hξ hν j hj child hs.1) hu _ c d i ha

theorem readMark_owner {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x)
    (hw : Witnessed (plan).draws x) (h : Fin (V.H+1)) (c : Fin 16) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) {p : (plan).T} (hp : 0 < x.count p)
    (hl : (src (v₀ p)).2 ≠ none) (hu : level P V (v₀ p) = h.val)
    {t : (plan).T} (ht : 0 < x.count t)
    (hv : verifies id h.val (rankTest (m-d.val/2) h.val i) (v₀ t))
    (he : (R₀ x).index h.val (src (v₀ t)).1.lo = (R₀ x).index h.val (src (v₀ p)).1.lo) :
    e.readMark t h.val c d i = e.readMark p h.val c d i := by
  let ω : Ω := ⟨_,(plan).proj.accepted hx⟩
  have hr (a) : (R₀ x).r a = TurnRead.rank ω.val a := by
    rw [projectedRanks,dif_pos ((plan).proj.accepted hx)]
    rfl
  have h₁ : labelled P V (v₀ t) ω := ⟨Flow.Tree.positive_map _ ht,(Tally.verifier_geometry hv).1⟩
  have h₂ : labelled P V (v₀ p) ω := ⟨Flow.Tree.positive_map _ hp,hl⟩
  exact e.readMark_path hx hw h c d i hp
    ((Tally.owns_iff (R₀ x) h₂ hr hu _).mpr he) ht
    ((Tally.owns_iff (R₀ x) h₁ hr rfl _).mpr rfl) hv.1

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
