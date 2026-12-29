/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketMarkFlow
public import IntervalSums.PacketMarkName
public import IntervalSums.PacketArmRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Data preserved while following a single threshold

The endpoints, seed, originating leaf and block index agree even
when the packets at the two ends of the edge have different witnesses.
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
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)



def Packet.leafName (p : saved) (h : ℕ) (b : Fin 16) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) (he : p.descent h b d) : Origin.MarkName M d :=
  let j := p.routeIndex h b d he
  (p.monitor.data j).nameAt (p.monitor.scope j) (p.transcript j) i

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x y : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "kid" => y.top.2.2.2.2
set_option quotPrecheck true

variable {h : ℕ} (b : Fin 16) {d : Fin (Full.cap m)}
  {i : Fin (perfect (m-d.val/2)).size} {a : Bool}
  (hx : x ∈ T.subtrees) (hc : paymentChild x.branches a = some y)
  (hp : MarkRoute.active id h (rankTest (m-d.val/2) h i) (src y.top.2.2.2.2.tuple))

include H hx hc hp

theorem mark_parent : (pkt).carriesMark h d i := by
  have he : Band.Route.carries G₀ (MarkRoute.active id h (rankTest (m-d.val/2) h i))
      (pkt).tuple (Wire.side a) :=
    ⟨_,by rw [H.test_port hx a,hc]; rfl,hp⟩
  have ho : Band.Route.onward G₀ (MarkRoute.active id h (rankTest (m-d.val/2) h i))
      (pkt).tuple := by cases a; exact Or.inl he; exact Or.inr he
  rcases (MarkRoute.branching id h _ (tracks k) (pkt).tuple).1 ho with hs|⟨v,hv,ha⟩
  · exact Or.inl hs
  rw [← Option.some.inj hv] at ha
  exact Or.inr ha

theorem mark_geometry :
    (pkt).height = (kid).height + 1 ∧
    H.ranks.index h (src (pkt).tuple).1.lo = H.ranks.index h (src (kid).tuple).1.lo := by
  have hl : (src (kid).tuple).2 ≠ none := by
    obtain ⟨_,he,_⟩ := hp
    rw [he]; simp
  have ht := Flow.Tree.count_top_of_mem_subtrees hx
  have hu := Flow.Tree.count_top_of_mem_subtrees (payment_mem hx hc)
  obtain ⟨hh,hj⟩ := H.index_parent ht hu a (H.pay_edge hx hc) hl
  have he := ((pkt).carries_depth (H.mark_parent hx hc hp)).1
  refine ⟨hh,?_⟩
  have add : h = (pkt).height + (h-(pkt).height) := (Nat.add_sub_of_le he).symm
  conv => lhs; rw [add,RankData.index_add]
  conv => rhs; rw [add,hh,Nat.add_assoc,RankData.index_add,pow_add,pow_one,← Nat.div_div_eq_div_mul]
  rw [← hh]
  exact congrArg (· / 2^(h-(pkt).height)) hj

set_option maxHeartbeats 600000 in
theorem mark_edge :
    ((pkt).descent h b d ↔ (kid).descent h b d) ∧
    (pkt).seed = (kid).seed ∧
    ∀ he : (pkt).descent h b d, ∀ hf : (kid).descent h b d,
      (pkt).endpoints h b d = (kid).endpoints h b d ∧
      (pkt).leafName h b d i he = (kid).leafName h b d i hf := by
  obtain ⟨_,ht⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hx)
  obtain ⟨_,hu⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees (payment_mem hx hc))
  have hl : (src (kid).tuple).2 ≠ none := by
    obtain ⟨_,he,_⟩ := hp
    rw [he]; simp
  have hedge := H.pay_edge hx hc
  have hv := ht.join_verifier hu a hedge hl
  have h₁ := H.mark_parent hx hc hp
  have hh := (H.mark_geometry hx hc hp).1
  have he := (pkt).next_slot h b d (kid) hh ((pkt).carries_depth h₁).1
  have hcont := (pkt).down_continues (b := b) h₁
  refine ⟨?_,ht.join_seed hu a hedge,?_⟩
  · have hey : Placement.enabled (kid).context.1 (Cuts.downChildSlot ((pkt).downSlot h b d)) ↔
        (pkt).descent h b d := hv.down.child _ hcont
    rw [he] at hey
    exact hey.symm
  intro hen hf
  obtain ⟨_,heq,_,hr⟩ := (pkt).descend h b d (kid) hh hv hen h₁
  obtain ⟨hi,_,hj⟩ := Cuts.continues_child hcont
  rw [he] at hi hj
  have hh' := ht.join_header hu a hedge hl ((kid).downSlot h b d) hi hf
  rw [hj] at hh'
  let j := (pkt).routeIndex h b d hen
  let l := (kid).routeIndex h b d hf
  obtain ⟨hz,hz'⟩ := Watch.readAt_point (D:=(pkt).monitor) (D':=(kid).monitor)
    j l rfl rfl (z:=(pkt).transcript) (w:=(kid).transcript l) hr
  exact ⟨heq.symm,Point.read_name ((pkt).monitor.data j) ((kid).monitor.data l)
    ((pkt).monitor.scope j) ((kid).monitor.scope l) hz hz' hh'.symm
    ((kid).mark_mem hf (Or.inr hp))⟩

end VerifierTree
end
end IntervalSums.TurnRead.Physical
