/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierPrediction
public import IntervalSums.PacketScore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The payoff as a function of ranks, seed and argument selection

All header classes, transcripts, placements and internal addresses
disappear from the selected payoff. In particular a zero-band target
always has label zero, independently of any comparison.
-/
namespace IntervalSums.RankData.Cuts
open Upper Upper.NamedKey Upper.NamedKey.PatternRoles

theorem request_upper (H m h i : ℕ) (p : Pattern) (a : Bool) :
    requestBands H m h i p ≤ m - (requestDistance H m h i p a).val/2 := by
  cases a
  · exact min_le_left _ _
  · exact min_le_right _ _

end IntervalSums.RankData.Cuts

namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Heights
open Classical PatternRoles GridFit RankData TurnRead.Physical
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m M : ℕ} {I : Type} [Fintype I] (d : Heights n I H)
    (R : RankData n H) (seed : PhysicalSeeds m M) (α : I → ℝ)
    (h i : ℕ) (p : Pattern) (a : Bool) (x : ℝ)

def pairLabel (k : Fin (Full.cap m)) (l : ℕ) (hl : l ≤ m - k.val/2) :=
  (point (Grid.dyadic (Nat.zero_le l) hl)
    (d.pairVector h (R.block h (Cuts.requestIndex i p a)) (R.block h i) k seed α
      (Packet.forecastDir p a)) x).val

theorem pairLabel_congr {k k' : Fin (Full.cap m)} {l l' : ℕ}
    (hl : l ≤ m - k.val/2) (hl' : l' ≤ m - k'.val/2) (he : k = k') (he' : l = l') :
    d.pairLabel R seed α h i p a x k l hl = d.pairLabel R seed α h i p a x k' l' hl' := by
  subst k' l'
  rfl

theorem pairLabel_zero (k : Fin (Full.cap m)) (h₀ : 0 ≤ m - k.val/2) :
    d.pairLabel R seed α h i p a x k 0 h₀ = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.le_of_lt_succ
  exact (point (Grid.dyadic (Nat.zero_le 0) h₀)
    (d.pairVector h (R.block h (Cuts.requestIndex i p a)) (R.block h i) k seed α
      (Packet.forecastDir p a)) x).isLt

def canonicalLabel :=
  d.pairLabel R seed α h i p a x (Cuts.requestDistance H m h i p a)
    (Cuts.requestBands H m h i p) (Cuts.request_upper H m h i p a)

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Heights

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : EndpointMode) (α : I → ℝ)
    (R : RankData n V.H) (seed : PhysicalSeeds m M)

def canonicalPayoff (z : Z) (sel : Bool → Option Bool) :=
  if hp : sel ≠ fun _ => none then
    let p : Pattern := ⟨sel,hp⟩
    let h := RankData.level P (Scale.levels P V) z
    let i := R.index h (P.addr z).cut
    let d := heights P V μ hμ weighted
    let q := 2 ^ Cuts.requestBands V.H m h i p
    let label := fun a => d.canonicalLabel R seed α h i p a (d.T h (d.anchor ((P.addr z).index,a)))
    Target.payoff P (Scale.levels P V) p q z (Target.bucket q h (R.r (P.addr z).cut))
      (label false) (label true)
  else (P.addr z).score.eval 1 1

end
end IntervalSums.TurnRead.Physical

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
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W


attribute [local instance] Policy.fin

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2



local notation "coords" => heights P V μ hμ weighted
local notation "owner" => src (Packet.tuple (topP))

include ht

theorem proxy_label {p : Pattern} {z : Z} (hz : (topP).startsAt weight p z) (a : Bool) :
    (topP).proxyLabel p a z =
      (coords).canonicalLabel H.ranks (topP).seed α levelAt (H.blockIndex t) p a
        ((coords).T levelAt ((coords).anchor ((P.addr z).index,a))) := by
  let x := (coords).T levelAt ((coords).anchor ((P.addr z).index,a))
  have hl : (topP).bandCount p ≤ m - ((topP).forecastDistance p a).val/2 :=
    upper (distances P V m (topP).tuple) levelAt (0,p,0) a
  refine Eq.trans ?_ ((coords).pairLabel_congr H.ranks (topP).seed α levelAt (H.blockIndex t)
    p a x hl _ (H.forecast_distance t ht hz.1 p a) (H.forecast_bands t ht hz.1 p))
  rcases Nat.eq_zero_or_pos ((topP).bandCount p) with h|h
  · have hs : (topP).proxyLabel p a z < 2^(topP).bandCount p / 2^0 :=
      (point (Grid.dyadic (Nat.zero_le _) hl) ((topP).predicted p a) x).isLt
    have hz' : (topP).proxyLabel p a z = 0 := by rw [h] at hs; norm_num at hs; omega
    rw [hz']
    exact (((coords).pairLabel_congr H.ranks (topP).seed α levelAt (H.blockIndex t)
      p a x hl (Nat.zero_le _) rfl h).trans ((coords).pairLabel_zero _ _ _ _ _ _ _ _ _ _)).symm
  rw [Packet.proxyLabel,H.predicted_true t ht hz h a]
  rfl

theorem proxy_payoff {z : Z} (hz : (topP).targets z) (hnz : weight z ≠ 0) :
    (topP).proxyPayoff H.ranks z =
      canonicalPayoff P V μ hμ weighted α H.ranks (topP).seed z ((topP).selection z) := by
  rw [canonicalPayoff]
  split
  · rename_i hp
    let p : Pattern := ⟨(topP).selection z,hp⟩
    have hs : (topP).startsAt weight p z :=
      ((topP).startsAt_iff weight z p).mpr ⟨hz.1,hnz,hz.2.1,rfl,hz.2.2⟩
    have hh : RankData.level P (Scale.levels P V) z = levelAt := hz.2.1
    dsimp only
    rw [(topP).proxyPayoff_eq H.ranks p z rfl,H.proxy_label t ht hs false,
      H.proxy_label t ht hs true,hh,H.target_index t ht hs,Packet.targetLabel,
      H.forecast_bands t ht hz.1 p]
  · rename_i hp
    exact (topP).proxyPayoff_none H.ranks z (not_not.mp hp)


include H in
theorem uniform_seed : (topP).seed = T.top.2.2.2.2.seed := by
  apply Eq.symm
  refine Flow.System.Valid.propagate H.accepted.2 (fun t => t.2.2.2.2.seed) ?_ ht
  intro u v hu hv b he
  obtain ⟨_,h₁⟩ := H.witness u hu
  obtain ⟨_,h₂⟩ := H.witness v hv
  exact h₁.join_seed h₂ b he

omit ht in
theorem sampled_canonical :
    sampledValue weight T =
      T.total fun v => ∑ z, if v.2.2.2.2.targets z then
        weight z * canonicalPayoff P V μ hμ weighted α H.ranks T.top.2.2.2.2.seed z
          (v.2.2.2.2.selection z) else 0 := by
  rw [sampledValue,dif_pos H.projected]
  change proxyValue weight T H.ranks = _
  rw [proxyValue,← Tree.accumulate_top]
  refine Tree.accumulate_eq_total T _ _ ?_
  intro x hx
  have hc := Tree.count_top_of_mem_subtrees hx
  refine Finset.sum_congr rfl fun z _ => ?_
  split
  · rename_i hz
    by_cases hw : weight z = 0
    · simp [hw]
    rw [H.proxy_payoff x.top hc hz hw,H.uniform_seed x.top hc]
  rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
