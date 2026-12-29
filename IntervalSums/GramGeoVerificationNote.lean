/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.VerificationNote
public import IntervalSums.GramGeoDownPresenceTrace
public import IntervalSums.GramBuildPort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verification entries retained by a common state
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

variable (α : I → ℝ)
    (b : PhysicalSeeds m M)
local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "monitorAt" => watch P V μ hμ weighted hn α
local notation "siteAt" => (fun v : Choice P V k => placement P V v μ hμ weighted hn m)

def AgreeAt (F : Fin 16 × Route m → Prop)
    (v : Choice P V k) (j : (cat).Key v b) (w : Choice P V k) (l : (cat).Key w b) :=
  ∀ s, F s →
    (Placement.enabled j.1 s ↔ Placement.enabled l.1 s) ∧
    Cuts.pathCells (siteAt v) (j.1,b) s = Cuts.pathCells (siteAt w) (l.1,b) s ∧
    ∀ (he : Placement.enabled j.1 s) (hf : Placement.enabled l.1 s),
      HEq ((show (monitorAt v (j.1,b)).Transcript from j.2) ⟨s,he⟩)
          ((show (monitorAt w (l.1,b)).Transcript from l.2) ⟨s,hf⟩)

local notation "sameAt" => AgreeAt P V μ hμ weighted hn α b

theorem agree_refl (F : Fin 16 × Route m → Prop)
    (v : Choice P V k) (j : (cat).Key v b) : sameAt F v j v j :=
  fun _ _ => ⟨Iff.rfl,rfl,fun _ _ => HEq.rfl⟩

theorem agree_trans (F : Fin 16 × Route m → Prop)
    (v : Choice P V k) (j : (cat).Key v b) (w : Choice P V k) (l : (cat).Key w b)
    (t : Choice P V k) (c : (cat).Key t b)
    (a : sameAt F v j w l) (a' : sameAt F w l t c) : sameAt F v j t c := by
  intro s hs
  obtain ⟨ha,hb,hc⟩ := a s hs
  obtain ⟨ha',hb',hc'⟩ := a' s hs
  exact ⟨ha.trans ha',hb.trans hb',fun he hf => (hc he (ha.mp he)).trans (hc' (ha.mp he) hf)⟩

theorem at_pick (x : Legal (TurnRead.base P V k)) (v : Choice P V k) (hv : 0 < (trees x).count v) :
    ((cat).atKey trees v b ((cat).pick x v b)).mass x ≠ 0 := by
  rw [CatalogueData.at_mass,if_pos ⟨hv,rfl⟩]
  exact one_ne_zero

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
