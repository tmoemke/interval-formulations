/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalReportSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Additive mark observations on arbitrary legal derivations

The tuple which verifies a pivot can recover the source distance from
turn memory. Filter its private report by that distance and retention.
The surviving reports are exactly the realized sites. Summing them
therefore recovers every single-mark statistic with the common seed.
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

def observedMark (h : Fin (V.H+1)) (dir : Option Bool) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) (t : (plan).T) :
    Option (PacketPlan.VerifierName M d) :=
  if d = sourceDistance P V m (v₀ t) h.val dir ∧ Site.retained dir d then
    e.readMark t h.val (Cuts.sourceColor dir) d i
  else none

theorem observedMark_eq (hk : m+Full.cap m ≤ k) (hD : 0 < Scale.digits ε)
    {x : Flow.Tree (plan).T} (hx : (plan).system.Accepted x) (hw : Witnessed (plan).draws x)
    (h : Fin (V.H+1)) (dir : Option Bool) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) {t : (plan).T} (ht : 0 < x.count t)
    (hv : verifies id h.val (rankTest (m-d.val/2) h.val i) (v₀ t))
    (u : PacketPlan.VerifierName M d) :
    let z := (R₀ x).index h.val (src (v₀ t)).1.lo
    e.observedMark h dir d i t = some u ↔
      d = Site.range V.H m h.val z dir ∧ Site.retained dir d ∧ Cuts.present (R₀ x) h.val z dir ∧
        u = Tally.siteName (R₀ x) D₀ h.val dir d i ((op).seed x) z := by
  intro z
  rw [observedMark,(plan).verifier_distance hk hx ht hv dir]
  split
  · rename_i hgate
    obtain ⟨p,hp,ho⟩ := (plan).owner hx h.isLt.le (src (v₀ t)).1.lo
    have hu := ho.2.1
    let ω : Ω := ⟨_,(plan).proj.accepted hx⟩
    have lab : labelled P V (v₀ p) ω := ⟨Flow.Tree.positive_map _ hp,ho.1⟩
    have hr (a) : (R₀ x).r a = TurnRead.rank ω.val a := by
      rw [projectedRanks,dif_pos ((plan).proj.accepted hx)]
      rfl
    have hz := (Tally.owns_iff (R₀ x) lab hr hu _).mp ho
    have hd : d = sourceDistance P V m (v₀ p) (level P V (v₀ p)) dir := by
      rw [Tally.distance (R₀ x) _ lab hr (show Full.cap m ≤ k by omega),hu,← hz]
      exact hgate.1
    have hs := e.readMark_source hk hD hx hw hp ho.1 (hu.trans_lt h.isLt) dir d hd hgate.2 i
    dsimp only at hs
    rw [hu,← hz] at hs
    rw [e.readMark_owner hx hw h _ d i hp ho.1 hu ht hv hz,hs]
    change d = Site.range V.H m h.val z dir ∧ Site.retained dir d at hgate
    rw [and_iff_right hgate.1,and_iff_right hgate.2]
    split
    · rename_i hpr
      rw [Option.some.injEq,and_iff_right hpr,eq_comm]
    · rename_i hpr
      exact iff_of_false (by simp) (fun a => hpr a.1)
  · rename_i hn'
    exact iff_of_false (by simp) (fun a => hn' ⟨a.1,a.2.1⟩)

theorem verifier_names (hk : m+Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    (plan).HasVerifierNames (op).seed := by
  rintro ⟨h,dir,d⟩ i
  refine ⟨e.observedMark h dir d i,?_⟩
  intro x hx hw t ht hv u
  exact (e.observedMark_eq hk hD hx hw h dir d i ht hv u).trans
    (Tally.siteName_iff R₀ x D₀ h dir d i ((op).seed x) _
      ((R₀ x).index_mem _ _) u)

theorem additive_marks (hk : m+Full.cap m ≤ k) (hD : 0 < Scale.digits ε) :
    (plan).AdditiveMarks (op).seed :=
  (plan).additive_of_names (op).seed (by omega) (e.verifier_names hk hD)

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
