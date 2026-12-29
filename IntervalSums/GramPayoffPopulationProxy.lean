/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGeoVerificationNote
public import IntervalSums.PacketPopulationBands
public import IntervalSums.GramPayoffEntry
public import IntervalSums.GramGeoPacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common proxy labels at a target
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "forecastAt" => forecast P V μ hμ weighted hn α
local notation "codeAt" => forecastCode P V μ hμ weighted hn α
local notation "cutAt" => anchorCut P V μ hμ weighted (m := m)

namespace Packet
variable (a : Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)
    (w : Z → ℝ) (R : RankData n V.H) (p : Pattern)

abbrev bandCount :=
  common (distances P V m a.tuple) (level P V a.tuple) (0,p,0)

abbrev firstRole (j : Fin (a.bandCount p)) : a.Roles :=
  startRole (distances P V m a.tuple) (level P V a.tuple) p j

def startsAt (z : Z) := (a.schedule w).serves (src a.tuple) (0,p,0) z

def targetLabel (z : Z) :=
  Target.bucket (2^a.bandCount p) (level P V a.tuple) (R.r (P.addr z).cut)

def predicted (b : Bool) := forecastAt a.tuple a.context a.transcript (0,p,0) b

def proxyLabel (b : Bool) (z : Z) :=
  (point (Grid.dyadic (Nat.zero_le (a.bandCount p))
    (upper (distances P V m a.tuple) (level P V a.tuple) (0,p,0) b))
      (a.predicted p b) (cutAt a.tuple (0,p,0) b (some z))).val

def correction (z : Z) :=
  Target.payoff P (Scale.levels P V) p (2^a.bandCount p) z (a.targetLabel R p z)
    (a.proxyLabel p false z) (a.proxyLabel p true z) -
  Target.payoff P (Scale.levels P V) p (2^a.bandCount p) z (a.targetLabel R p z) 0 0

def proxyScore (z : Z) :=
  ∑ p : Pattern, if a.startsAt w p z then a.correction R p z else 0

theorem proxyScore_eq {z : Z} (hz : a.startsAt w p z) :
    a.proxyScore w R z = a.correction R p z := by
  rw [proxyScore,sum_eq_single_of_mem p (mem_univ _),if_pos hz]
  intro p' _ hne
  exact if_neg fun ht => hne (Subtype.ext (ht.2.2.2.1.symm.trans hz.2.2.2.1))

theorem proxyScore_zero {z : Z} (hz : ∀ p, ¬a.startsAt w p z) :
    a.proxyScore w R z = 0 := sum_eq_zero fun p _ => if_neg (hz p)

theorem proxyScore_none {z : Z} (hz : (a.schedule w).pattern z = fun _ => none) :
    a.proxyScore w R z = 0 :=
  a.proxyScore_zero w R fun p h => p.property (h.2.2.2.1.symm.trans hz)

theorem proxyScore_unlabelled (hl : (src a.tuple).2 = none) (z : Z) :
    a.proxyScore w R z = 0 :=
  a.proxyScore_zero w R fun _ h => h.1 hl

theorem proxyScore_weight_zero {z : Z} (hw : w z = 0) : a.proxyScore w R z = 0 :=
  a.proxyScore_zero w R fun _ h => h.2.1 hw

def contribution (j : Fin (a.bandCount p)) (z : Z) :=
  let v := codeAt a.tuple a.context a.transcript (a.firstRole p j) (some z)
  Target.difference P (Scale.levels P V) p (2^a.bandCount p) j.val z (a.targetLabel R p z)
    v.2.1.val v.2.2.val

open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision Anchor.Subdivision.Witness

def Ordered (b : Bool) : Prop :=
  let d := exponent (distances P V m a.tuple) (level P V a.tuple) (0,p,0) b
  ∀ i j, (perfect d).leftOf i j → a.predicted p b i ≤ a.predicted p b j

theorem sum_contribution (ho : 0 < a.bandCount p → ∀ b, a.Ordered p b) (z : Z) :
    ∑ j : Fin (a.bandCount p), a.contribution R p j z = a.correction R p z :=
  Target.pair_telescope_if P (Scale.levels P V) p
    (upper (distances P V m a.tuple) (level P V a.tuple) (0,p,0) false)
    (upper (distances P V m a.tuple) (level P V a.tuple) (0,p,0) true)
    (a.predicted p false) (a.predicted p true)
    (fun h => ho h false) (fun h => ho h true)
    (cutAt a.tuple (0,p,0) false) (cutAt a.tuple (0,p,0) true) z (a.targetLabel R p z)

theorem correction_zero (hd : a.bandCount p = 0) (z : Z) : a.correction R p z = 0 := by
  rw [← a.sum_contribution R p (fun h => (h.ne' hd).elim)]
  exact sum_eq_zero fun j _ => (Nat.not_lt_zero _ (j.isLt.trans_eq hd)).elim

end Packet

variable [Fintype Z]
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}

namespace PacketWitness
variable {ω : Legal (TurnRead.base P V k)} {t : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω t)

local notation "a" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)

include ht

theorem ordered {p : Pattern} {z : Z} (hz : (a).startsAt weight p z)
    (hd : 0 < (a).bandCount p) (b : Bool) : (a).Ordered p b := by
  have hp : ((cat).atKey trees (a).tuple (a).seed (a).key).mass ω ≠ 0 := by
    rw [ht.key]
    exact at_pick (k := k) (m := m) (M := M) P V μ hμ weighted hn α (a).seed ω _ ht.occurs
  have hl : ((a).schedule weight).live (src (a).tuple) (0,p,0) :=
    ⟨⟨Nat.zero_le _,hd⟩,z,hz⟩
  have he := forecast_eq P V μ hμ weighted hn α (a).tuple (a).context
    (a).transcript ω hp hk weight (0,p,0) hl rfl b
  unfold Packet.Ordered Packet.predicted
  rw [he]
  exact Origin.vector_ordered _ _ _

end PacketWitness

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
