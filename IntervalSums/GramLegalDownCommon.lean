/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalDownEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Descending information at a joined state

Two children with the same source inherit their data from a common
parent observation. This relation is transitive, so it survives
passage to the observation stored on a grammar port.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged
  Comparison.Pivot.Band Anchor.Subdivision.Witness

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

variable (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "site" => legalPlacement P V μ hμ mode hn m

open Decorated RankData

local notation "Slot" => Fin 16 × PatternRoles.Route m

def DownAgree (b : PhysicalSeeds m M) (v : Tuple) (j : (book).Key v b)
    (z : Tuple) (l : (book).Key z b) : Prop :=
  src z = src v ∧
  Cuts.DownAgree (site v) (j.1,b) (site z) (l.1,b) ∧
  (∀ s, Cuts.inherited s → Placement.enabled j.1 s →
    Cuts.pathHeader (site v) (j.1,b) s = Cuts.pathHeader (site z) (l.1,b) s) ∧
  ∀ s, Cuts.inherited s → ∀ (hv : Placement.enabled j.1 s)
    (hz : Placement.enabled l.1 s) (i : Fin (perfect (m-s.2.1.val/2)).size),
    i ∈ (routeScope v s hv.1).K → e.downName v b j s hv i = e.downName z b l s hz i

omit [DecidableEq (Choice P V k)] in
theorem scope_eq {v z : Tuple} (h : src z = src v) (s : Slot)
    (hf : Placement.fits s.2.1 (PatternRoles.Route.level s.2)) :
    routeScope z s hf = routeScope v s hf := by
  rw [routeScope,routeScope,h]

theorem down_trans {b : PhysicalSeeds m M} {v z a : Tuple} {j : (book).Key v b}
    {l : (book).Key z b} {c : (book).Key a b}
    (h : e.DownAgree b v j z l) (g : e.DownAgree b z l a c) :
    e.DownAgree b v j a c := by
  refine ⟨g.1.trans h.1,⟨fun s ht => (h.2.1.enabled s ht).trans (g.2.1.enabled s ht),
    fun s ht => (h.2.1.cells s ht).trans (g.2.1.cells s ht)⟩,
    fun s ht he => (h.2.2.1 s ht he).trans (g.2.2.1 s ht ((h.2.1.enabled s ht).mp he)),?_⟩
  intro s ht hv ha i hi
  have hz := (h.2.1.enabled s ht).mp hv
  exact (h.2.2.2 s ht hv hz i hi).trans (g.2.2.2 s ht hz ha i
    (by rw [scope_eq h.1]; exact hi))

theorem common_down {b : PhysicalSeeds m M} {v z p : Tuple}
    {j : (book).Key v b} {l : (book).Key z b} {c : (book).Key p b}
    (hs : src z = src v) (h : e.DownEdge v p b j c) (g : e.DownEdge z p b l c) :
    e.DownAgree b v j z l := by
  have ha := h.1.agree g.1
  refine ⟨hs,ha,fun s ht he => (h.2.1 s ht he).trans
    (g.2.1 s ht ((ha.enabled s ht).mp he)).symm,?_⟩
  intro s ht hv hz i hi
  have hp := ((h.1.parent s ht).mp hv).2
  exact (h.2.2 s ht hv hp i hi).trans (g.2.2 s ht hz hp i
    (by rw [scope_eq hs]; exact hi)).symm

theorem down_transfer {b : PhysicalSeeds m M} {v z p : Tuple}
    {j : (book).Key v b} {l : (book).Key z b} {c : (book).Key p b}
    (h : e.DownEdge v p b j c) (g : e.DownAgree b v j z l) :
    e.DownEdge z p b l c := by
  refine ⟨⟨?_,fun s ht => (g.2.1.enabled s ht).symm.trans (h.1.parent s ht),
    fun s ht => (g.2.1.cells s ht).symm.trans (h.1.cells s ht)⟩,?_,?_⟩
  · intro s hs
    exact (g.2.1.enabled _ (Cuts.continues_child hs).1).symm.trans (h.1.child s hs)
  · intro s ht hz
    have hv := (g.2.1.enabled s ht).mpr hz
    exact (g.2.2.1 s ht hv).symm.trans (h.2.1 s ht hv)
  intro s ht hz hp i hi
  have hv := (g.2.1.enabled s ht).mpr hz
  rw [scope_eq g.1] at hi
  exact (g.2.2.2 s ht hv hz i hi).symm.trans (h.2.2 s ht hv hp i hi)

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
