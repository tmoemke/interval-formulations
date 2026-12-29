/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformOffers
public import IntervalSums.UniformCandidate
public import IntervalSums.UniformCanonical
public import IntervalSums.PacketVerifierPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar value on every tree with coded endpoints

Both selection tests refer to physical candidates, even when the
first test makes a mistake. The order of the tests breaks ties.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {s : Direct.Site.CoverSeed n m} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W)}

open RankData

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)
    {t : PacketTuple P V hε hε' μ hμ (EndpointMode.coded (Direct.Site.rule (heights P V μ hμ false) α s)) hn α raw W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))

open Direct
local notation "mode" => EndpointMode.coded (Site.rule (heights P V μ hμ false) α s)

theorem coded_selection (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) :
    (pkg).selection z = codedSelection P V μ hμ α s M H.ranks z := by
  funext b
  have he := admits_self P V μ hμ α s M H.ranks z b
  have hf := admits_near P V μ hμ α s M H.ranks z b
  rw [hz.2.1,H.cut_index ht hz] at he hf
  rw [← H.forecast_lookup t ht hz.1 b] at hf
  rw [← H.own_offer ht hz.1 b] at he
  have hk := hf.trans (H.near_test ht hz b).symm
  rw [packet_test z hz b,codedSelection,if_congr he.symm rfl rfl,if_congr hk.symm rfl rfl]

theorem sampled_coded :
    sampledValue weight T =
      ∑ z, weight z * codedValue P V μ hμ α s H.ranks T.top.2.2.2.2.seed z := by
  rw [H.sampled_canonical,H.sum_targets (fun p z => weight z *
    canonicalPayoff P V μ hμ mode α H.ranks T.top.2.2.2.2.seed z (p.selection z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : (H.targetPacket z).selection z = _ := H.coded_selection (t := H.targetTuple z)
    (node_count (T := T) (H.targetNode z)) (H.target_spec z)
  rw [he,canonical_coded]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
