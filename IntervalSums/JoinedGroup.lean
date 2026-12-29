/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.VerificationNote
public import IntervalSums.ReservedPorts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Address groups on edges glued from different samples

The distribution of a finite list alone need not reveal the group
that produced it. A common deterministic observation preserves the
entire address group and both search policies at inherited heights.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)

variable (α : I → ℝ)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (b : PhysicalSeeds m M)
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)
local notation "trees" => pick P V k hε hε'
local notation "monitorAt" => watch P V hε hε' μ hμ weighted hn α
local notation "siteAt" => (fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m)

variable [Fintype Z] (weight : Z → ℝ) (hk : m + Full.cap m ≤ k)
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight
local notation "policyAt" => search P V hε hε' μ hμ weighted hn α
local notation "tags" => obs P V hε hε' (cat) b

def CertifiedData (v : Choice P V k) (j : (cat).Key v b) (r : Role m) :=
  ((sched v (j.1,b)).group (src v) r, policyAt v (j.1,b) r)

local notation "dataAt" => CertifiedData P V hε hε' μ hμ weighted hn α raw b weight

include hk in
theorem data_edge (p t : Choice P V k) (x : Samples P V)
    (hp : 0 < (trees x).count p) (ht : 0 < (trees x).count t)
    (hc : (kids p).Has (src t)) (hl : (src t).2 ≠ none) (j : Linked m) :
    dataAt p ((cat).pick x p b) (parent j) = dataAt t ((cat).pick x t b) j.val := by
  have ha := (TurnRead.exact P V k hε hε' x.1.property x.2).choose_spec
  obtain ⟨hb,_⟩ := Schedule.occupied (carries k) ha.1.2 hp hc
  have h := certified_edge P V hε hε' μ hμ weighted hn t p
    (((cat).pick x t b).1,b) (((cat).pick x p b).1,b) x ⟨ht,hl⟩ ⟨hp,(hb hl).1⟩ hc rfl rfl
    hk weight α j
  exact Prod.ext h.1 (funext h.2.2)

include hk in
theorem data_note (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Samples P V} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (tags).token u x = (tags).token u y) (j : Linked m) :
    dataAt v ((cat).pick x v b) j.val = dataAt w ((cat).pick y w b) j.val := by
  refine inherit_edge P V hε hε' (cat) b
    (fun p t q l => dataAt p t j.val = dataAt q l j.val)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => Eq.trans) u ?_ hv sv hw sw he
  intro p hc a b' ha hb hh z t hz sz ht st
  have h₁ := data_edge P V hε hε' μ hμ weighted hn α raw b weight hk p z a ha hz
    (by rwa [sz]) (by rwa [sz]) j
  have h₂ := data_edge P V hε hε' μ hμ weighted hn α raw b weight hk p t b' hb ht
    (by rwa [st]) (by rwa [st]) j
  rw [hh] at h₁
  exact h₁.symm.trans h₂

include hk in
theorem data_joined {x y : Samples P V} {p v : Choice P V k}
    (hp : 0 < (trees x).count p) (hv : 0 < (trees y).count v)
    (hc : (kids p).Has (src v)) (hl : (src v).2 ≠ none)
    (he : (tags).token (src v) x = (tags).token (src v) y) (j : Linked m) :
    dataAt p ((cat).pick x p b) (parent j) = dataAt v ((cat).pick y v b) j.val := by
  obtain ⟨t,ht,st⟩ := child_exists P V k hε hε' x hp hc
  exact (data_edge P V hε hε' μ hμ weighted hn α raw b weight hk p t x hp ht
    (by rwa [st]) (by rwa [st]) j).trans
    (data_note P V hε hε' μ hμ weighted hn α raw b weight hk (src v) hl ht st hv rfl he j)

end
end IntervalSums.TurnRead.Physical
