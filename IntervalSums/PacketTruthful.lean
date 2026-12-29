/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common witnesses for all packets on a truthful input

A positive occurrence has positive expected count under the same word
and shift. We can therefore use that input as its local witness.
-/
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

private theorem count_change {U : Type} {a b : DecidableEq U} {T : Flow.Tree U} {t : U}
    (h : 0 < @Flow.Tree.count U a T t) : 0 < @Flow.Tree.count U b T t := by
  cases Subsingleton.elim a b
  exact h

theorem truthful_witness (ω : Samples P V)
    (i : ((planAt).law ω).Ω) (hi : 0 < ((planAt).law ω).weight i)
    (t : fullTuple) (hc : 0 < (((planAt).law ω).draw i).count t) :
    witness ω t := by
  have ht : 0 < ((planAt).terms t).value ω := by
    rw [← (planAt).counts]
    exact (mul_pos hi (count_change hc)).trans_le (Finset.single_le_sum
      (f := fun j => ((planAt).law ω).weight j * (((planAt).law ω).draw j).count t)
      (fun j _ => mul_nonneg (((planAt).law ω).nonneg j)
        ((((planAt).law ω).draw j).count_nonneg t)) (Finset.mem_univ i))
  obtain ⟨hv,b,j,hj,he⟩ :=
    (cat).noted_witness hε hε' runs views shape edgeOf edgeNormal realAt
      x₀ score ω t ht.ne'
  let r := (cat).annotateAt trees G₀ runs _ ω b t.1 hv (realAt ω t.1 hv b)
  exact packet_of_local P V hε hε' μ hμ weighted hn weight α hk raw probe
    ω t.1 hv b t (r.reported j hj he)

theorem truthful_verifier (ω : Samples P V)
    (i : ((planAt).law ω).Ω) (hi : 0 < ((planAt).law ω).weight i) :
    VerifierTree (P := P) (V := V) (raw := raw) weight hk probe (((planAt).law ω).draw i) := by
  refine ⟨(planAt).support ω i hi,?_⟩
  intro t hc
  exact ⟨ω,truthful_witness P V hε hε' μ hμ weighted hn weight α hk raw probe
    x₀ score ω i hi t (count_change hc)⟩

end
end IntervalSums.TurnRead.Physical
