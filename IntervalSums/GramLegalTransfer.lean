/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalPorts
public import IntervalSums.ObservationTransfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Inherited observations for packet experiments on legal trees

At a join the parent and child can be witnessed by different trees.
To relate the two keys at the child state it suffices to check pairs
of occurrences with identical parent tuple and parent key.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged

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

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)
local notation "trees" => fun ω : Ω => ω.val
local notation "G₀" => base P V k
local notation "N₀" => CatalogueData.Note m M Ω
local notation "U₀" => Decorated.State n V.H (Scale.digits ε) S (Fin (2^k))

namespace PacketExperiment

variable [Fintype (Legal (base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "A₀" => assignment book e.run e.view e.format e.edge e.normal e.real

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "v₀" => e.plan.proj.tuple

theorem inherit_key {p v : e.plan.T} {ω ν : Ω} (hp : e.Origin p ω) (hv : e.Origin v ν)
    (i : Port) (he : e.plan.system.port p i = e.plan.system.port v .source)
    (u : U₀) (hsrc : (G₀).src (v₀ v) = u)
    (R : ∀ a, (book).Key a (e.seedAt v) → ∀ b, (book).Key b (e.seedAt v) → Prop)
    (hr : ∀ a j, R a j a j) (ht : ∀ a j b l z c, R a j b l → R b l z c → R a j z c)
    (parent : ∀ t, ((G₀).kids t).Has u → ∀ x y : Ω, 0 < x.val.count t → 0 < y.val.count t →
      (book).pick x t (e.seedAt v) = (book).pick y t (e.seedAt v) →
      ∀ a b, 0 < x.val.count a → (G₀).src a = u → 0 < y.val.count b → (G₀).src b = u →
      R a ((book).pick x a (e.seedAt v)) b ((book).pick y b (e.seedAt v)))
    {a : Tuple} (ha : 0 < ω.val.count a) (hs : (G₀).src a = u) :
    R a ((book).pick ω a (e.seedAt v)) (v₀ v) ((book).pick ν (v₀ v) (e.seedAt v)) := by
  let d := (book).observations trees G₀ (e.seedAt v)
  have hc : d.token u ω = d.token u ν := by
    subst u
    exact (e.joined hp hv i he).2 _ (d.token_common _)
  have hi : ∀ t j, (G₀).port t j = some u → ∀ x, d.here x t → ∃ z, d.AtSource u x z := by
    intro t j hj x hx
    rcases PatternRoles.Schedule.port_cases j hj with h|h
    · exact ⟨t,hx,h⟩
    exact x.property.2.child_exists hx h
  have inherited : d.Inherited u R := by
    intro t j hj x y hx hy heq b c hb hc'
    rcases PatternRoles.Schedule.port_cases j hj with h|h
    · have h₁ := Ordinary.source_unique (eraseProjection (rules k))
        x.property.2 hb.1 hx (hb.2.trans h.symm)
      have h₂ := Ordinary.source_unique (eraseProjection (rules k))
        y.property.2 hc'.1 hy (hc'.2.trans h.symm)
      subst b c
      rw [heq]
      exact hr _ _
    exact parent t h x y hx hy heq b c hb.1 hb.2 hc'.1 hc'.2
  obtain ⟨hν,_⟩ := hv
  exact d.transport u R hi hr ht inherited (v := a) (w := v₀ v) ⟨ha,hs⟩ ⟨hν,hsrc⟩ hc

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
