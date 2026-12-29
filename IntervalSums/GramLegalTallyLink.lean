/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalTallyKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the billed exponent from the two ends of an arm

The source and receiver can carry keys from different legal derivations.
Their own cuts are fixed by their tuples. Agreement of the two scale
pairs then identifies the actual maximum for the projected tree.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
  Direct Enlarged Upper.Uniform

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

variable {n k m M : ℕ} {S A I Z Ω : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)]

namespace Tally

variable {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode} {hn : 0 < n}
    {v : Choice P V k} {w : Key n m M}

local notation "D₀" => heights P V μ hμ mode
local notation "site" => legalPlacement P V μ hμ mode hn m v

def LocalKey (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (mode : EndpointMode) (hn : 0 < n)
    (v : Choice P V k) (w : Key n m M) : Prop :=
  ∃ ω : Legal (base P V k), labelled P V v ω ∧
    w.1 = (legalPlacement P V μ hμ mode hn m v).choose M ω

variable (hv : LocalKey μ hμ mode hn v w) {d : Fin (Full.cap m)} {a : Bool}
    {B : Marks.Block} (hl : B.lo = (src v).1.lo.val) (hu : B.hi + 1 = (src v).1.hi.val + 1)

include hv hl hu

theorem LocalKey.atSource (he : Placement.enabled w.1 (Cuts.switchDownSlot d a)) :
    ∃ D, Cuts.pathScales site w (Cuts.switchDownSlot d a) =
      some (Cuts.blockScales B D ((D₀).T (level P V v))) := by
  obtain ⟨ω,hv,hw⟩ := hv
  obtain ⟨r,hr,_⟩ := legal_selected P V m v ω hv
  obtain ⟨_,_,_,_,hc⟩ := Cuts.source_scales (legalNode P V m v) D₀ hn r hr w hw d a he B hl hu
  exact ⟨_,hc⟩

theorem LocalKey.atTarget (he : Placement.enabled w.1 (Cuts.receiving d a)) :
    ∃ D, Cuts.pathScales site w (Cuts.receiving d a) =
      some (Cuts.blockScales D B ((D₀).T (level P V v))) := by
  obtain ⟨ω,hv,hw⟩ := hv
  obtain ⟨r,hr,_⟩ := legal_selected P V m v ω hv
  exact Cuts.target_scales (legalNode P V m v) D₀ hn r hr w hw d a he B hl hu

end Tally

namespace PacketPlan

variable {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode} {hn : 0 < n}
    (L : PacketPlan (k := k) P V μ hμ mode hn m M) [Fintype (Choice P V k)]

local notation "v₀" => L.proj.tuple
local notation "atSlot" => fun t => legalPlacement (k := k) P V μ hμ mode hn m (v₀ t)

/-- The skeleton of the designated key itself gives the correct fee exponents. -/
def ReadsWidths (w : L.T → Key n m M) : Prop :=
  ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
    ∀ t, 0 < x.count t → (src (v₀ t)).2 ≠ none →
      Tally.Accurate (m := m) (heights P V μ hμ mode) (projectedRanks L.proj x) (v₀ t)
        (fun a => Tally.width (skeleton (w t).1)
          (sourceDistance P V m (v₀ t) (level P V (v₀ t)) (some a)) a)

theorem ReadsWidths.hasWidths {w : L.T → Key n m M} (h : L.ReadsWidths w) :
    L.HasWidths :=
  ⟨fun t a => Tally.width (skeleton (w t).1)
    (sourceDistance P V m (v₀ t) (level P V (v₀ t)) (some a)) a,h⟩

theorem reads_of_links (w : L.T → Key n m M)
    (hkey : ∀ t ω, 0 < Layout.Choices.mass L.draws ω t → (src (v₀ t)).2 ≠ none →
      Tally.LocalKey μ hμ mode hn (v₀ t) (w t))
    (live : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
      ∀ t : L.T, 0 < x.count t → (src (v₀ t)).2 ≠ none → ∀ a : Bool,
      let u := level P V (v₀ t)
      let R := projectedRanks L.proj x
      let i := R.index u (src (v₀ t)).1.lo
      let d := sourceDistance P V m (v₀ t) u (some a)
      Site.retained (some a) d →
      (Placement.enabled (w t).1 (Cuts.switchDownSlot d a) ↔ Cuts.present R u i (some a)) ∧
      (Placement.enabled (w t).1 (Cuts.switchDownSlot d a) →
        ∃ j, 0 < x.count j ∧ (src (v₀ j)).2 ≠ none ∧
          level P V (v₀ j) = u ∧ R.index u (src (v₀ j)).1.lo = Cuts.dest i (some a) ∧
          Placement.enabled (w j).1 (Cuts.receiving d a) ∧
          Cuts.pathScales ((atSlot) t) (w t) (Cuts.switchDownSlot d a) =
            Cuts.pathScales ((atSlot) j) (w j) (Cuts.receiving d a))) :
    L.ReadsWidths w := by
  intro x hx hpos t ht hl a hret
  obtain ⟨hp,he⟩ := live x hx hpos t ht hl a hret
  unfold Tally.observed
  split
  · rename_i hpr
    have hc := hp.mpr hpr
    obtain ⟨j,hj,hj',hlev,hindex,hrecv,hs⟩ := he hc
    let ω : Legal (base P V k) := ⟨_,L.proj.accepted hx⟩
    let R := projectedRanks L.proj x
    have hr (c) : R.r c = TurnRead.rank ω.val c := by
      unfold R
      rw [projectedRanks,dif_pos (L.proj.accepted hx)]
      rfl
    have ha (b) (hb : 0 < x.count b) (hs : (src (v₀ b)).2 ≠ none) :
        labelled P V (v₀ b) ω := ⟨Flow.Tree.positive_map _ hb,hs⟩
    have hk (b) (hb : 0 < x.count b) (hs : (src (v₀ b)).2 ≠ none) :
        Tally.LocalKey μ hμ mode hn (v₀ b) (w b) := by
      obtain ⟨ξ,hξ⟩ := hpos b hb
      exact hkey b ξ hξ hs
    obtain ⟨h₁,h₂⟩ := Tally.block_bounds R _ (ha t ht hl) hr
    obtain ⟨h₃,h₄⟩ := Tally.block_bounds R _ (ha j hj hj') hr
    unfold R at h₃ h₄
    rw [hlev,hindex] at h₃ h₄
    obtain ⟨D',hd'⟩ := (hk t ht hl).atSource h₁ h₂ hc
    obtain ⟨B',hb'⟩ := (hk j hj hj').atTarget h₃ h₄ hrecv
    rw [hlev] at hb'
    have hcom := Cuts.join_scales (Option.some.inj (hd'.symm.trans (hs.trans hb')))
    refine (Tally.width_path ((atSlot) t) (w t) _ a).trans ?_
    rw [hd',hcom]
    rfl
  · rename_i hpr
    exact Classical.byContradiction fun h => hpr (hp.mp
      ((Tally.width_enabled _ _ _).mp (Option.isSome_iff_ne_none.mpr h)))

theorem hasWidths_of_links (w : L.T → Key n m M)
    (hkey : ∀ t ω, 0 < Layout.Choices.mass L.draws ω t → (src (v₀ t)).2 ≠ none →
      Tally.LocalKey μ hμ mode hn (v₀ t) (w t))
    (live : ∀ x : Flow.Tree L.T, L.system.Accepted x → Witnessed L.draws x →
      ∀ t : L.T, 0 < x.count t → (src (v₀ t)).2 ≠ none → ∀ a : Bool,
      let u := level P V (v₀ t)
      let R := projectedRanks L.proj x
      let i := R.index u (src (v₀ t)).1.lo
      let d := sourceDistance P V m (v₀ t) u (some a)
      Site.retained (some a) d →
      (Placement.enabled (w t).1 (Cuts.switchDownSlot d a) ↔ Cuts.present R u i (some a)) ∧
      (Placement.enabled (w t).1 (Cuts.switchDownSlot d a) →
        ∃ j, 0 < x.count j ∧ (src (v₀ j)).2 ≠ none ∧
          level P V (v₀ j) = u ∧ R.index u (src (v₀ j)).1.lo = Cuts.dest i (some a) ∧
          Placement.enabled (w j).1 (Cuts.receiving d a) ∧
          Cuts.pathScales ((atSlot) t) (w t) (Cuts.switchDownSlot d a) =
            Cuts.pathScales ((atSlot) j) (w j) (Cuts.receiving d a))) :
    L.HasWidths :=
  PacketPlan.ReadsWidths.hasWidths L (L.reads_of_links w hkey live)

end PacketPlan

end
end IntervalSums.TurnRead.Physical.Build.Closed
