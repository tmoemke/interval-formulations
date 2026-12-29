/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTruthful
public import IntervalSums.SeedAverage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The root seed law on a fixed input

The seed at the root is tested by a sum over all locations supported
on root states. Location marginals suffice to recover its full law,
even if the gluing procedure changes the dependence between branches.
-/
namespace IntervalSums.Flow.System
open Classical
noncomputable section

variable {U V : Type} {G : System U V} {s : U} {x : Tree V}

theorem Valid.sum_root_test (hx : G.Valid s x) (hG : G.RootsSeparate) (f : V → ℝ) :
    x.total (fun t => if G.root (G.src t) then f t else 0) =
      if G.root s then f x.top else 0 := by
  induction hx with
  | leaf => rfl
  | @unary t q h _ _ ih =>
    have hn : ¬ G.root q := fun hr => hG t q hr (by rw [h]; rfl)
    rw [Tree.total,ih,if_neg hn,add_zero]
    rfl
  | @split t q p h _ _ _ _ ih ih' =>
    have hn : ¬ G.root q := fun hr => hG t q hr (by rw [h]; exact Or.inl rfl)
    have hn' : ¬ G.root p := fun hr => hG t p hr (by rw [h]; exact Or.inr rfl)
    rw [Tree.total,ih,ih',if_neg hn,if_neg hn',add_zero,add_zero]
    rfl

end
end IntervalSums.Flow.System

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

open Finset Comparison.Pivot.Band.MarkRoute
attribute [local instance] Policy.fin

local notation "coords" => heights P V μ hμ weighted

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include H

local notation "systemAt" => Ports.system G₀ (envAt) (saved)

theorem root_seed_total (f : PhysicalSeeds m M → ℝ) :
    T.total (fun t => if (G₀).root (src t.2.2.2.2.tuple) then f t.2.2.2.2.seed else 0) =
      f T.top.2.2.2.2.seed := by

  have hs : (systemAt).RootsSeparate :=
    (Ports.erase G₀ envAt saved).rootsSeparate ((eraseProjection (rules k)).rootsSeparate
      (ordinary_rootsSeparate P _ _ _ _))
  have he := H.accepted.2.sum_root_test hs (fun t => f t.2.2.2.2.seed)
  rw [if_pos H.accepted.1] at he
  refine Eq.trans ?_ he
  rw [← T.sum_nodes,← T.sum_nodes]
  refine sum_congr rfl fun j _ => ?_
  have hj : 0 < T.count (T.tupleAt j) := by
    rw [← T.count_nodes]
    exact sum_pos (fun _ _ => one_pos) ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨_,hw⟩ := H.witness _ hj
  rw [← hw.tuple]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "views" => listRun_view P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "realAt" => listRun_realize P V hε hε' μ hμ weighted hn weight α hk raw (lifted)
local notation "route" => listRouting P V hε hε' μ hμ weighted hn weight α hk
local notation "witness" => PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ weighted hn α raw W → ℝ)

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw (lifted) x₀ score
local notation "edgeOf" => listEdge P V hε hε' μ hμ weighted hn weight α
local notation "edgeNormal" => listEdge_normal P V hε hε' μ hμ weighted hn weight α
local notation "shape" => format P V m k
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw



theorem truthful_seed (ω : Samples P V) (f : PhysicalSeeds m M → ℝ) :
    ((planAt).law ω).avg (fun T => f T.top.2.2.2.2.seed) =
      (Law.uniform (PhysicalSeeds m M)).avg f := by
  let L := (planAt).law ω
  let U := Law.uniform (PhysicalSeeds m M)
  let test (g : PhysicalSeeds m M → ℝ) (c : location) :=
    if (G₀).root (src c.1) then g c.2.1 else 0
  have he (g : PhysicalSeeds m M → ℝ) :
      L.avg (fun T => g T.top.2.2.2.2.seed) =
      ∑ v, U.avg (fun b =>
        if 0 < (trees ω).count v then test g ⟨v,b,(cat).pick ω v b⟩ else 0) := by

    refine Eq.trans ?_ (location_total P V hε hε' μ hμ weighted hn weight α hk raw probe
      x₀ score ω (test g))
    exact L.avg_congr fun i hi => ((truthful_verifier P V hε hε' μ hμ weighted hn weight α hk
      raw probe x₀ score ω i hi).root_seed_total g).symm
  refine (he f).trans (Eq.trans ?_ ((he (fun _ => U.avg f)).symm.trans
    (L.avg_const ((planAt).normal ω) _)))
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : 0 < (trees ω).count v
  · by_cases hr : (G₀).root (src v)
    · simp only [hv,if_true,test,hr]
      exact (U.avg_const (Law.uniform_normal _) _).symm
    · simp only [hv,if_true,test,hr,if_false]
  · simp only [if_neg hv]

end
end IntervalSums.TurnRead.Physical
