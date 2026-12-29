/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalDown

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Descending transport inside one legal tree

A positive-depth request and its parent refer to the same physical
origin. The scope of the child is contained in the parent's scope.
Thus each retained leaf has the same name in both transcripts.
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

def routeScope (v : Tuple) (s : Slot)
    (hf : Placement.fits s.2.1 (PatternRoles.Route.level s.2)) : GridFit.Origin.Scope s.2.1 :=
  Placement.scopeAt id (src v).1.level.val ((src v).2.getD (Turns.memory k 0)) _ _ hf

def DownEdge (v p : Tuple) (b : PhysicalSeeds m M) (j : (book).Key v b) (l : (book).Key p b) :=
  Cuts.DownPresence (site v) (j.1,b) (site p) (l.1,b) ∧
  (∀ s, Cuts.inherited s → Placement.enabled j.1 s →
    Cuts.pathHeader (site v) (j.1,b) s =
      Cuts.pathHeader (site p) (l.1,b) (Cuts.downParentSlot s)) ∧
  ∀ s, Cuts.inherited s → ∀ (hv : Placement.enabled j.1 s)
    (hp : Placement.enabled l.1 (Cuts.downParentSlot s)) (i : Fin (perfect (m-s.2.1.val/2)).size),
    i ∈ (routeScope v s hv.1).K →
    e.downName v b j s hv i = e.downName p b l (Cuts.downParentSlot s) hp i

private def pointName {d : Fin (Full.cap m)} (i : Fin (perfect (m-d.val/2)).size)
    (A : GridFit.Origin M Unit d) : Origin.MarkName M d :=
  ⟨A.H,(A.W ()).leaf (A.hz ()) i⟩

theorem legal_down {v p : Tuple} {ω : Ω} (hv : labelled P V v ω) (hp : 0 < ω.val.count p)
    (child : (kids p).Has (src v)) (b : PhysicalSeeds m M) :
    e.DownEdge v p b ((book).pick ω v b) ((book).pick ω p b) := by
  obtain ⟨hl',hu,hl,hh⟩ := (Schedule.occupied (carries k) ω.property.2 hp child).1 hv.2
  obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω hv
  obtain ⟨r',hr',hX'⟩ := legal_selected P V m p ω ⟨hp,hl'⟩
  have h := hX'.trans hX.symm
  have hx := r.parent r' h hu hl (Nat.succ_le_succ hh)
  let d := heights P V μ hμ mode
  let f := legalNode P V m v
  let g := legalNode P V m p
  let w : Key n m M := (((book).pick ω v b).1,b)
  let a : Key n m M := (((book).pick ω p b).1,b)
  refine ⟨⟨Cuts.down_child_iff f g d hn r r' hr hr' w a rfl rfl h hu hx,
    Cuts.down_parent_iff f g d hn r r' hr hr' w a rfl rfl h hu hx,
    Cuts.down_cells_eq f g d hn r r' hr hr' w a rfl rfl h hu hx⟩,
    Cuts.down_headers f g d hn r r' hr hr' w a rfl rfl rfl h hu hx,?_⟩
  intro s hs hen hen' i hi
  obtain ⟨z,hz⟩ := Cuts.enabled_path f d hn r hr w rfl s hen
  subst s
  cases z with
  | inl t => exact (Nat.lt_irrefl 0 hs).elim
  | inr t =>
    have ht : 0 < t.depth := hs
    have hsub : (routeScope v _ hen.1).K ⊆ (routeScope p _ hen'.1).K := by
      unfold routeScope
      rw [legal_memory P V v ω hv r hX,legal_memory P V p ω ⟨hp,hl'⟩ r' hX']
      exact t.up_memory_subset h hu hx ht k
    have he := Cuts.down_points f g d hn r r' hr hr' w a rfl rfl (t.same_up h hu hx ht) rfl
    exact (e.downName_pick v b ω _ hen i hi).trans
      ((congrArg (pointName (M := M) (d := t.k) i) (eq_of_heq he)).trans
        (e.downName_pick p b ω _ hen' i (hsub hi)).symm)

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
