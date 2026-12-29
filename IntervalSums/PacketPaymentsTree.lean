/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPayments
public import IntervalSums.PacketVerifierTree
public import IntervalSums.PacketLabelsSubtree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cancellation of child payments on the whole tree

Every payment to an existing side is received once by that child,
and missing sides carry zero. The root is above all address levels.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

section Branch
variable {U T : Type} {G : System U T} {v : U} {x y z : Flow.Tree T}

theorem payment_port (hx : G.Valid v x) (b : Bool) :
    G.port x.top (Wire.side b) =
      (paymentChild x.branches b).map (fun y => G.src y.top) := by
  cases hx with
  | leaf t h => cases b <;> simp [System.port,h,Flow.Tree.top,Flow.Tree.branches,Wire.side,paymentChild]
  | unary t h hy =>
    cases b <;> simp [System.port,h,Flow.Tree.top,Flow.Tree.branches,Wire.side,paymentChild]
    exact hy.top.symm
  | split t h hy hz =>
    cases b <;> simp [System.port,h,Flow.Tree.top,Flow.Tree.branches,Wire.side,paymentChild]
    · exact hy.top.symm
    · exact hz.top.symm

private theorem self_mem (x : Flow.Tree T) : x ∈ x.subtrees := by
  cases x <;> exact List.mem_cons_self

theorem payment_mem (hx : x ∈ z.subtrees) {b : Bool} (hc : paymentChild x.branches b = some y) :
    y ∈ z.subtrees := by
  have hh : y ∈ x.subtrees := by
    cases x with
    | leaf => cases b <;> cases hc
    | unary t u =>
      cases b
      · cases hc
        exact List.mem_cons_of_mem _ (self_mem _)
      · cases hc
    | split t u w =>
      cases b <;> cases hc
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (self_mem _)))
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (self_mem _)))
  induction z with
  | leaf t =>
    simp [Flow.Tree.subtrees] at hx
    subst x
    exact hh
  | unary t u ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact hh
    · exact List.mem_cons_of_mem _ (ih h)
  | split t u w ih ih' =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact hh
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr ((List.mem_append.mp h).imp ih ih'))

end Branch

namespace VerifierTree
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

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x y : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    (C : Curves P V hε hε' μ hμ weighted hn α raw (D := W))

include H

theorem branch_port (hx : x ∈ T.subtrees) (b : Bool) :
    x.top.port (Wire.side b) =
      (paymentChild x.branches b).map (fun y => (systemAt).src y.top) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  exact payment_port (Flow.Tree.valid_subtree H.accepted.2 i) b

theorem pay_edge (hx : x ∈ T.subtrees) {b : Bool} (hc : paymentChild x.branches b = some y) :
    x.top.port (Wire.side b) = y.top.port .source := by
  rw [H.branch_port hx b,hc]
  rfl

theorem paid_side (hx : x ∈ T.subtrees) (b : Bool) :
    sendSide weight C x b =
      ((paymentChild x.branches b).map (receiving weight C)).getD 0 := by
  obtain ⟨_,ht⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hx)
  cases hc : paymentChild x.branches b with
  | none => exact ht.side_missing b C (by rw [H.branch_port hx b,hc]; rfl)
  | some y =>
    obtain ⟨_,hu⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees (payment_mem hx hc))
    exact ht.side_received hu b (H.pay_edge hx hc) C hc

theorem sending_eq (hx : x ∈ T.subtrees) :
    sending weight C x = x.childSum (receiving weight C) := by
  obtain ⟨_,ht⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hx)
  rw [ht.sending_sides C,H.paid_side C hx false,H.paid_side C hx true]
  cases x <;> simp [Flow.Tree.childSum,Flow.Tree.branches,paymentChild]

theorem receiving_zero : receiving weight C T = 0 := by
  obtain ⟨_,ht⟩ := H.witness _ T.count_top_pos
  have hr : level P V T.top.1 = V.H + 1 := H.accepted.1.1.1
  rw [ht.tuple] at hr
  let a := T.top.2.2.2.2
  have hz (r : a.Roles) : a.total weight r.val = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    unfold PairAddress.entry
    apply if_neg
    intro h
    have hu : RankData.level P (a.schedule weight).levels z ≤ V.H :=
      (a.schedule weight).levels.height_le _
    have he : RankData.level P (a.schedule weight).levels z =
        level P V T.top.2.2.2.2.tuple + r.val.1.val := h.1.1
    omega
  apply Finset.sum_eq_zero
  intro r _
  split
  · rw [Packet.sourcePay,hz r,zero_mul]
  · rfl

end VerifierTree
end
end IntervalSums.TurnRead.Physical
