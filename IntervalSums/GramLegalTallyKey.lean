/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalTallyPlan
public import IntervalSums.UniformSkeleton

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two width observations are fields of the stored skeleton

Each descending source slot is present exactly for an occupied neighbor.
Its common exponent is the dyadic exponent of the larger of the two
physical lengths. Neither the subdivision cells nor any seed are
needed to read it.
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

def width (W : Skeleton n m 16) (d : Fin (Full.cap m)) (a : Bool) : Option ℕ :=
  let j := Cuts.switchDownSlot d a
  (W (position j.1 (Route.source j.2),(Route.source j.2).1)).map fun z => z.2.1.2.val

variable (p : Placement n m 16 Ω) (w : Key n m M) (d : Fin (Full.cap m)) (a : Bool)

theorem width_path :
    width (skeleton w.1) d a = (Cuts.pathScales p w (Cuts.switchDownSlot d a)).map Prod.snd := by
  simp only [width,skeleton,Cuts.pathScales,ExpandedPositions.read,Option.map_map]
  rfl

theorem width_enabled :
    (width (skeleton w.1) d a).isSome ↔ Placement.enabled w.1 (Cuts.switchDownSlot d a) := by
  simp only [width,skeleton,Option.isSome_map,Placement.enabled,Cuts.switchDownSlot_fits,true_and]

variable (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (mode : EndpointMode) (hn : 0 < n)
    (v : Choice P V k) {ω : Legal (base P V k)} (hv : labelled P V v ω)
    (hw : w.1 = (legalPlacement P V μ hμ mode hn m v).choose M ω)

local notation "D₀" => heights P V μ hμ mode
local notation "u" => level P V v
local notation "source" => legalNode P V m v
local notation "site" => legalPlacement P V μ hμ mode hn m v

include hv hw

theorem width_eq :
    width (skeleton w.1) d a = observed D₀ (legalRanks P V ω) v a := by
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  rw [← hX,observed]
  have hi : r.X.index u (src v).1.lo = r.x := r.read _ le_rfl r.nonempty
  rw [hi]
  let B := r.X.block u r.x
  have hl : B.lo = (cuts P V v).lo := r.cuts.left.symm
  have hu : B.hi + 1 = (cuts P V v).hi := r.cuts.right.symm
  by_cases he : Placement.enabled w.1 (Cuts.switchDownSlot d a)
  · obtain ⟨y,hy,hne,hd,hsc⟩ := Cuts.source_scales source D₀ hn r hr w hw d a he B hl hu
    have hh := Cuts.dest_of_direction hne hd
    have hp : Cuts.present r.X u r.x (some a) := ⟨y,hy,hh⟩
    rw [width_path site,if_pos hp,Cuts.dest_eq hh]
    exact congrArg (Option.map Prod.snd) hsc
  have hp : ¬ Cuts.present r.X u r.x (some a) := by
    rintro ⟨y,hy,hy'⟩
    have hne : y = r.x ∨ y+1 = r.x ∨ r.x+1 = y := by
      cases a
      · exact Or.inr (Or.inr hy')
      exact Or.inr (Or.inl hy')
    have hd : Cuts.direction r.x y = some a := by
      cases a <;> simp [Cuts.direction] at hy' ⊢ <;> omega
    have hs := (Cuts.pair_at source D₀ hn r hr w hw (fun _ => 0) d y hy hne B
      (r.X.block u y) hl hu rfl rfl).1
    rw [hd,← Cuts.switch_source] at hs
    exact he hs
  rw [if_neg hp]
  exact Classical.byContradiction fun h => he ((width_enabled w d a).mp (Option.isSome_iff_ne_none.mpr h))

end Tally

namespace PacketPlan

variable {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode} {hn : 0 < n}
    (L : PacketPlan (k := k) P V μ hμ mode hn m M) [Fintype (Choice P V k)]

local notation "v₀" => L.proj.tuple
local notation "plant" => legalPlacement (k := k) P V μ hμ mode hn m

/-- It suffices that each enlarged tuple identifies the skeleton of the
projected occurrence on the slots that can receive an adjacent fee. -/
theorem hasWidths_of_slots (W : L.T → Skeleton n m 16)
    (he : ∀ x : Flow.Tree L.T, ∀ hx : L.system.Accepted x, Witnessed L.draws x →
      ∀ t : L.T, 0 < x.count t → (src (v₀ t)).2 ≠ none → ∀ a : Bool,
      let d := sourceDistance P V m (v₀ t) (level P V (v₀ t)) (some a)
      let ω : Legal (base P V k) := ⟨_,L.proj.accepted hx⟩
      Site.retained (some a) d →
        Tally.width (W t) d a = Tally.width (skeleton (((plant) (v₀ t)).choose M ω)) d a) :
    L.HasWidths := by
  refine ⟨fun t a => Tally.width (W t)
    (sourceDistance P V m (v₀ t) (level P V (v₀ t)) (some a)) a,?_⟩
  intro x hx hp t ht hl a hd
  let ω : Legal (base P V k) := ⟨_,L.proj.accepted hx⟩
  let w : Key n m M := (((plant) (v₀ t)).choose M ω,Classical.choice inferInstance)
  refine (he x hx hp t ht hl a hd).trans ?_
  rw [projectedRanks,dif_pos (L.proj.accepted hx)]
  exact Tally.width_eq w _ a μ hμ mode hn (v₀ t)
    (ω := ω) ⟨Flow.Tree.positive_map _ ht,hl⟩ rfl

end PacketPlan

end
end IntervalSums.TurnRead.Physical.Build.Closed
