/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierSite
public import IntervalSums.PacketSeed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Occupied verification edges in the sampled derivation

Every occupied tuple has a local witness. A projected child port can
therefore be followed to an occupied packet with its full incident
state. The canonical ranks below come from the projected tree itself.
-/
namespace IntervalSums.Flow
open System Upper.NamedKey.GridFit

theorem Tree.positive_map {V T : Type} [DecidableEq T] [DecidableEq V]
    {y : Tree T} {t : T} (p : T → V) (ht : 0 < y.count t) :
    0 < (y.map p).count (p t) := by
  induction y with
  | leaf a =>
    exact count_leaf_pos.mpr (congrArg p (count_leaf_pos.mp ht))
  | unary a y ih =>
    exact count_unary_pos.mpr ((count_unary_pos.mp ht).imp (congrArg p) ih)
  | split a y z ih ih' =>
    exact count_split_pos.mpr ((count_split_pos.mp ht).imp (congrArg p) (Or.imp ih ih'))

theorem System.Ports.follow {U V D W : Type} {G : System U V}
    [DecidableEq (Ports.Tuple V D W)] {T : Tree (Ports.Tuple V D W)}
    {t : Ports.Tuple V D W} {b : Bool} {v : U}
    (hy : (Ports.system G D W).Accepted T) (ht : 0 < T.count t)
    (he : G.port t.1 (Wire.side b) = some v) :
    ∃ u, 0 < T.count u ∧ (Ports.system G D W).port t (Wire.side b) =
      (Ports.system G D W).port u .source ∧ G.src u.1 = v := by
  let H := Ports.system G D W
  have hh : ∃ d, H.port t (Wire.side b) = some (v,d) := by
    cases b <;> simp only [Wire.side,Bool.false_eq_true,if_false,if_true] at he ⊢ <;>
      simp only [System.port,H,Ports.system] at he ⊢ <;>
      cases e : G.kids t.1 <;> rw [e] at he <;> cases he <;> exact ⟨_,rfl⟩
  obtain ⟨d,hd⟩ := hh
  have hc : (H.kids t).Has (v,d) := by
    cases b <;> simp only [Wire.side,Bool.false_eq_true,if_false,if_true,System.port] at hd <;>
      cases e : H.kids t <;> rw [e] at hd <;> cases hd <;> simp [Branch.Has]
  obtain ⟨u,hu,hs⟩ := hy.2.child_exists ht hc
  exact ⟨u,hu,hd.trans (congrArg some hs.symm),congrArg Prod.fst hs⟩

end IntervalSums.Flow

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

structure VerifierTree (weight : Z → ℝ) (hk : m + Full.cap m ≤ k)
    (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)
    (T : Flow.Tree fullTuple) : Prop where
  accepted : (Ports.system G₀ envAt saved).Accepted T
  witness : ∀ t, 0 < T.count t → ∃ x,
    PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t

namespace VerifierTree
variable {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

include H

theorem projected : (G₀).Accepted (T.map Prod.fst) :=
  (Ports.erase G₀ envAt saved).accepted H.accepted

def ranks : RankData n V.H :=
  Scale.decoded (Decorated.decode H.projected).choose_spec.2.1

theorem ranks_eq (j : Fin (n+1)) : H.ranks.r j = rank (T.map Prod.fst) j := rfl

theorem occupied (t : fullTuple) (ht : 0 < T.count t) :
    0 < (T.map Prod.fst).count t.2.2.2.2.tuple := by
  obtain ⟨_,hw⟩ := H.witness t ht
  rw [← hw.tuple]
  exact Flow.Tree.positive_map Prod.fst ht

theorem follow (t : fullTuple) (ht : 0 < T.count t) (b : Bool) (v : NodeState P V k)
    (he : (G₀).port t.2.2.2.2.tuple (Wire.side b) = some v) :
    ∃ u, 0 < T.count u ∧ t.port (Wire.side b) = u.port .source ∧
      src u.2.2.2.2.tuple = v := by
  obtain ⟨_,hw⟩ := H.witness t ht
  rw [← hw.tuple] at he
  obtain ⟨u,hu,hp,hs⟩ := Ports.follow H.accepted ht he
  obtain ⟨_,hc⟩ := H.witness u hu
  exact ⟨u,hu,hp,by rw [← hc.tuple]; exact hs⟩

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

local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)

local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe

attribute [local instance] Program.Plan.states Program.Plan.tuples Program.Plan.eqS Program.Plan.eqT

variable [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : PacketTuple P V hε hε' μ hμ weighted hn α raw W → ℝ)
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ) (s : AcceptedWord P → ℝ)
    (ht : ∑ ω, s ω = 1)
    (hp : Signed.Positive s (Program.records P
      ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.layout
        (pick P V k hε hε')) a g))

local notation "planAt" => listPlan P V hε hε' μ hμ weighted hn weight α hk raw (lifted) x₀ score
local notation "F₀" => Signed.sampler P _ (Program.Plan.sample P _ a g (planAt))
  (Program.Plan.separated (planAt)) s ht hp

private theorem cast_count {U : Type} {a b : DecidableEq U} {T : Flow.Tree U} {t : U}
    (h : 0 < @Flow.Tree.count U a T t) : 0 < @Flow.Tree.count U b T t := by
  cases Subsingleton.elim a b
  exact h

theorem packet_derivation (i : (F₀).law.Ω) (hi : 0 < (F₀).law.weight i) :
    VerifierTree (P := P) (V := V) (raw := raw) weight hk probe ((F₀).law.draw i) := by
  refine ⟨(F₀).supports i hi,?_⟩
  intro t hc
  exact packet_witness P V hε hε' μ hμ weighted hn weight α hk raw probe x₀ score
    a g s ht hp i hi t (cast_count hc)

end
end IntervalSums.TurnRead.Physical
