/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalReportCheck

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The report at a source is the mark on the projected block pair

The width determines the header and the endpoint cells. The terminal
checks supply one coordinate in each leaf. Replaying all these checks
identifies the absolute name, even when the local origin and the
projected tree disagree on ranks elsewhere.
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

open Upper.Uniform

theorem readMark_source (hk : m + Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x) (hw : Witnessed (plan).draws x)
    {p : (plan).T} (hp : 0 < x.count p) (hl : (src (v₀ p)).2 ≠ none)
    (hu : level P V (v₀ p) < V.H+1)
    (dir : Option Bool) (d : Fin (Full.cap m))
    (hd : d = sourceDistance P V m (v₀ p) (level P V (v₀ p)) dir)
    (hrt : Site.retained dir d) (i : Fin (perfect (m-d.val/2)).size) :
    let h := level P V (v₀ p)
    let z := (R₀ x).index h (src (v₀ p)).1.lo
    e.readMark p h (Cuts.sourceColor dir) d i =
      if Cuts.present (R₀ x) h z dir then
        some (Tally.siteName (R₀ x) D₀ h dir d i ((op).seed x) z) else none := by
  intro h z
  let ω : Ω := ⟨_,(plan).proj.accepted hx⟩
  have lab : labelled P V (v₀ p) ω := ⟨Flow.Tree.positive_map _ hp,hl⟩
  have hr (a) : (R₀ x).r a = TurnRead.rank ω.val a := by
    rw [projectedRanks,dif_pos ((plan).proj.accepted hx)]
    rfl
  obtain ⟨ξ,hξ⟩ := (op).origin hw hp
  let b := seed₀ p
  let j := (book).pick ξ (v₀ p) b
  let w : Key n m M := (j.1,b)
  have he : e.withScan.savedKey p = w := e.withScan.savedKey_eq hξ
  have key : Tally.LocalKey μ hμ mode hn (v₀ p) w := ⟨ξ,⟨hξ.choose,hl⟩,rfl⟩
  have eq (a : Bool) (ha : dir = some a) :
      Tally.width (skeleton w.1) d a = Tally.observed D₀ (R₀ x) (v₀ p) a := by
    subst dir
    rw [hd] at hrt ⊢
    rw [← he]
    exact e.withScan.saved_reads (by omega) hD x hx hw p hp hl a hrt
  have iff := key.down_iff (R₀ x) lab hr dir d eq
  have rr (l) : e.readMark p h (Cuts.sourceColor dir) d l =
      e.report (v₀ p) b j 0 (Cuts.sourceColor dir) d l := by
    rw [e.readMark_eq hξ,reportAt]
    have hz : (⟨min (h-level P V (v₀ p)) m,by omega⟩ : Fin (m+1)) = 0 := by
      apply Fin.ext
      simp [h]
    rw [hz]
  rw [rr,report,(op).shared_seed hx hw hp]
  dsimp only
  split_ifs with hen hpr hpr
  · have hc (l) : Tally.contains (e.downName (v₀ p) b j (Cuts.sourceSlot d dir) hen l)
        (Anchor.Subdivision.coords ((R₀ x).block h z) (m-d.val/2) ((D₀).T h)
          ((perfect (m-d.val/2)).orderAt 0 l)) := by
      have hh := rr l
      rw [report] at hh
      dsimp only at hh
      rw [dif_pos hen] at hh
      exact e.readMark_checked (by omega) hx hw ⟨_,hu⟩ _ d l hp hl rfl hh
    have hh := (key.down_site (R₀ x) lab hr dir d eq hen).2
    have hn' := e.downName_source (v₀ p) b j ξ rfl key (R₀ x) lab hr dir d eq hen hc i
    exact congrArg some (Prod.ext hh (Prod.ext hn' rfl))
  · exact (hpr (iff.mp hen)).elim
  · exact (hen (iff.mpr hpr)).elim
  · rfl

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
