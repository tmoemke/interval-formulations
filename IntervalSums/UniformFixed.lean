/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBundle
public import IntervalSums.PacketEstimateSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One family of stored rows for all endpoint policies and objectives

Use the physical layout and omit the endpoint indices from its keys.
An ordinary row is selected by padding the two missing indices with
zero. Any coded layout has the very same row at that key.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.Uniform Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hn : 0 < n) (m M : ℕ)

local notation "ord" => installed P V hε hε' μ hμ false hn 0 (blankRaw P V m M)
local notation "choices" => Choice P V (Size.memory m)
local notation "trees" => pick P V (Size.memory m) hε hε'

def fixedFamily :=
  GridFit.Family.fromCodes (ord).catalogue (fun _ x => vacant M x)
    (fun v ω => skeleton ((ord).catalogue.choose ω v))

variable (r : EndpointRule) (α : I → ℝ)
local notation "adapted" => installed P V hε hε' μ hμ (EndpointMode.coded r) hn α (blankRaw P V m M)
local notation "storage" => fixedFamily P V hε hε' μ hμ hn m M
local notation "site" => fun v : choices => placement P V hε hε' v μ hμ false hn m

theorem same_skeleton (v : Choice P V (Size.memory m))
    (ω : AcceptedWord P × Fin (2^V.H)) :
    skeleton ((adapted).catalogue.choose ω v) = skeleton ((ord).catalogue.choose ω v) := by
  change skeleton ((placement P V hε hε' v μ hμ (EndpointMode.coded r) hn m).choose M ω) =
    skeleton ((placement P V hε hε' v μ hμ false hn m).choose M ω)
  rw [coded_placement]
  let d := (site) v
  exact skeleton_encode
    (ExpandedPositions.pack (fun b i => d.coord b i (d.ref b i)) (d.entry ω) M)
    (EndpointMode.coded r) d.mode d.height (fun b i => d.coord b i (d.ref b i))

theorem fixed_agrees : (storage).Agrees trees (adapted).catalogue := by
  intro v ω _ seed b
  let W := (adapted).catalogue.choose ω v
  let W' := vacant M ((storage).code v ω)
  have he : skeleton W = skeleton W' :=
    (same_skeleton P V hε hε' μ hμ hn m M r α v ω).trans (skeleton_vacant M _).symm
  have hh := coded_supply P V hε hε' μ hμ hn r v W W' seed he
  have hb := Supply.bundleAt_eq (distances P V m v) (level P V v)
    (verify P V hε hε' μ hμ (EndpointMode.coded r) hn α v (W,seed))
    (verify P V hε hε' μ hμ false hn 0 v (W',seed))
    (compareAt P V hε hε' μ hμ (EndpointMode.coded r) hn α v (W,seed))
    (compareAt P V hε hε' μ hμ false hn 0 v (W',seed)) b hh
  exact congrArg (fun z => Bundle.point z ω) hb

end
end IntervalSums.TurnRead.Physical

