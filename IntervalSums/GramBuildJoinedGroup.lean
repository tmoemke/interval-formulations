/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildCode
public import IntervalSums.CommonList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transporting the certified address group across legal derivations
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

variable [Fintype Z] (weight : Z → ℝ) (hk : m + Full.cap m ≤ k)
local notation "sched" => localSchedule P V μ hμ weighted hn weight
local notation "policyAt" => search P V μ hμ weighted hn α
local notation "tags" => obs P V (cat) b

def CertifiedData (v : Choice P V k) (j : (cat).Key v b) (r : Role m) :=
  ((sched v (j.1,b)).group (src v) r, policyAt v (j.1,b) r)

local notation "dataAt" => CertifiedData (k := k) (m := m) (M := M) P V μ hμ weighted hn α b weight

include hk in
theorem data_edge (p t : Choice P V k) (x : Legal (TurnRead.base P V k))
    (hp : 0 < (trees x).count p) (ht : 0 < (trees x).count t)
    (hc : (kids p).Has (src t)) (hl : (src t).2 ≠ none) (j : Linked m) :
    dataAt p ((cat).pick x p b) (parent j) = dataAt t ((cat).pick x t b) j.val := by
  obtain ⟨hb,_⟩ := Schedule.occupied (carries k) x.property.2 hp hc
  have h := certified_edge P V μ hμ weighted hn t p
    (((cat).pick x t b).1,b) (((cat).pick x p b).1,b) x ⟨ht,hl⟩ ⟨hp,(hb hl).1⟩ hc rfl rfl
    hk weight α j
  exact Prod.ext h.1 (funext h.2.2)

include hk in
theorem data_note (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Legal (TurnRead.base P V k)} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (tags).token u x = (tags).token u y) (j : Linked m) :
    dataAt v ((cat).pick x v b) j.val = dataAt w ((cat).pick y w b) j.val := by
  refine inherit_edge P V (cat) b
    (fun p t q l => dataAt p t j.val = dataAt q l j.val)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => Eq.trans) u ?_ hv sv hw sw he
  intro p hc a b' ha hb hh z t hz sz ht st
  have h₁ := data_edge P V μ hμ weighted hn α b weight hk p z a ha hz
    (by rwa [sz]) (by rwa [sz]) j
  have h₂ := data_edge P V μ hμ weighted hn α b weight hk p t b' hb ht
    (by rwa [st]) (by rwa [st]) j
  rw [hh] at h₁
  exact h₁.symm.trans h₂

include hk in
theorem data_joined {x y : Legal (TurnRead.base P V k)} {p v : Choice P V k}
    (hp : 0 < (trees x).count p) (hv : 0 < (trees y).count v)
    (hc : (kids p).Has (src v)) (hl : (src v).2 ≠ none)
    (he : (tags).token (src v) x = (tags).token (src v) y) (j : Linked m) :
    dataAt p ((cat).pick x p b) (parent j) = dataAt v ((cat).pick y v b) j.val := by
  obtain ⟨t,ht,st⟩ := child_exists P V k x hp hc
  exact (data_edge P V μ hμ weighted hn α b weight hk p t x hp ht
    (by rwa [st]) (by rwa [st]) j).trans
    (data_note P V μ hμ weighted hn α b weight hk (src v) hl ht st hv rfl he j)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
