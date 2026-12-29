/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactSelection
public import IntervalSums.PacketVerifierPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Selection from the rank vector alone

The active pattern does not depend on the comparison objective or the
seed. A source contributes precisely in its own or its neighboring block,
with the required distance and endpoint certificate.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)




def rankSelection (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (m M : ℕ)
    (R : RankData n V.H) (z : Z) (b : Bool) : Option Bool :=
  let h := RankData.level P (Scale.levels P V) z
  let j := R.index h (P.addr z).cut
  let u := endpointCut P z b
  let k := PatternRoles.lookup V.H m h (Turns.memory _ j) b
  let c := heights P V μ hμ weighted
  if 0 < m ∧ R.index h u = j ∧ certAt R c h j u (PatternRoles.singleton m) M then some false
  else if 0 < k.val ∧ k.val/2 < m ∧
      (if b then j+1 = R.index h u else R.index h u+1 = j) ∧ certAt R c h j u k M
    then some true else none

def rankValue (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (α : I → ℝ)
    (R : RankData n V.H) (s : PhysicalSeeds m M) (z : Z) :=
  canonicalPayoff P V μ hμ weighted α R s z (rankSelection P V μ hμ weighted m M R z)

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x y : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "kid" => y.top.2.2.2.2
set_option quotPrecheck true

variable {t : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))

theorem rank_selection (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) :
    (pkg).selection z = rankSelection P V μ hμ weighted m M H.ranks z := by
  funext b
  have hs := H.self_iff ht hz b
  have hr := H.neighbor_iff ht hz b
  rw [H.forecast_lookup t ht hz.1 b] at hr
  unfold rankSelection
  dsimp only
  rw [hz.2.1,H.actual_index ht hz]
  rw [if_congr hs.symm rfl rfl,if_congr hr.symm rfl rfl]
  cases (pkg).selection z b with
  | none => simp
  | some a => cases a <;> simp

theorem sampled_rank_value :
    sampledValue weight T =
      ∑ z, weight z * rankValue P V μ hμ weighted α H.ranks T.top.2.2.2.2.seed z := by
  rw [H.sampled_canonical,H.sum_targets (fun p z => weight z *
    canonicalPayoff P V μ hμ weighted α H.ranks T.top.2.2.2.2.seed z (p.selection z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : (H.targetPacket z).selection z = _ := H.rank_selection (t := H.targetTuple z)
    (node_count (T := T) (H.targetNode z)) (H.target_spec z)
  rw [he]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
