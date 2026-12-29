/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTariffTree
public import IntervalSums.PacketVerifierTerminal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Conservation of a test of a single source mark

Along a strict threshold route there is at most one continuing child.
A payment unchanged on such edges can therefore be evaluated either
at the original source or at the unique verifying occurrence.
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



namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T x y : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

set_option quotPrecheck false
local notation "pkt" => x.top.2.2.2.2
local notation "kid" => y.top.2.2.2.2
set_option quotPrecheck true

variable (h z : ℕ) (f : PacketTuple P V hε hε' μ hμ weighted hn α raw W → ℝ)

def StableTest (T : Flow.Tree fullTuple) :=
  ∀ (x y : Flow.Tree fullTuple) (b : Bool), x ∈ T.subtrees →
    paymentChild x.branches b = some y →
    active id h z (src y.top.2.2.2.2.tuple) → f x.top = f y.top

def testIn (t : fullTuple) : ℝ := if active id h z (src t.2.2.2.2.tuple) then f t else 0
def testSide (t : fullTuple) (b : Bool) : ℝ :=
  if Band.Route.carries G₀ (active id h z) t.2.2.2.2.tuple (Wire.side b) then f t else 0

include H

theorem test_port (hx : x ∈ T.subtrees) (b : Bool) :
    (G₀).port (pkt).tuple (Wire.side b) =
      (paymentChild x.branches b).map (fun y : Flow.Tree fullTuple => Decorated.src y.top.2.2.2.2.tuple) := by
  obtain ⟨_,ht⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees hx)
  cases hc : paymentChild x.branches b with
  | none =>
    have he := H.branch_port hx b
    rw [hc,Option.map_none] at he
    cases hp : (G₀).port (pkt).tuple (Wire.side b) with
    | none => rfl
    | some v =>
      have hn := he.symm.trans (ht.port _ _ hp)
      contradiction
  | some y =>
    obtain ⟨_,hu⟩ := H.witness _ (Flow.Tree.count_top_of_mem_subtrees (payment_mem hx hc))
    exact ht.join_port hu b (H.pay_edge hx hc)

variable (hf : StableTest h z f T)
include hf

theorem test_side (hx : x ∈ T.subtrees) (b : Bool) :
    testSide h z f x.top b =
      ((paymentChild x.branches b).map (fun y => testIn h z f y.top)).getD 0 := by
  unfold testSide Band.Route.carries
  rw [H.test_port hx b]
  cases hc : paymentChild x.branches b with
  | none => simp
  | some y =>
    simp only [Option.map_some,Option.some.injEq,exists_eq_left',Option.getD_some,testIn]
    split
    · exact hf x y b hx hc ‹_›
    · rfl

theorem test_children (hx : x ∈ T.subtrees) :
    x.childSum (fun y => testIn h z f y.top) =
      if Band.Route.onward G₀ (active id h z) (pkt).tuple then f x.top else 0 := by
  have he : x.childSum (fun y => testIn h z f y.top) =
      testSide h z f x.top false + testSide h z f x.top true := by
    rw [H.test_side h z f hf hx false,H.test_side h z f hf hx true]
    cases x <;> simp [Flow.Tree.childSum,Flow.Tree.branches,paymentChild]
  rw [he]
  have hu := (MarkRoute.branching id h z (tracks k) (pkt).tuple).2
  have hu' : Band.Route.carries G₀ (active id h z) (pkt).tuple .left →
      ¬ Band.Route.carries G₀ (active id h z) (pkt).tuple .right := hu
  by_cases hl : Band.Route.carries G₀ (active id h z) (pkt).tuple .left
  · simp [testSide,Wire.side,Band.Route.onward,hl,hu' hl]
  simp [testSide,Wire.side,Band.Route.onward,hl]

theorem test_total (hh : h ≤ V.H+1) :
    T.total (fun t => if source h (Decorated.src t.2.2.2.2.tuple) then f t else 0) =
    T.total (fun t => if verifies id h z t.2.2.2.2.tuple then f t else 0) := by
  refine telescope_total T _ _ (testIn h z f) ?_ ?_
  · intro x hx
    rw [H.test_children h z f hf hx]
    have hn : source h (Decorated.src x.top.2.2.2.2.tuple) → ¬ MarkRoute.active id h z (Decorated.src x.top.2.2.2.2.tuple) := by
      rintro hs ⟨_,_,hp⟩
      exact hp.1.ne hs.1
    have hu : Band.Route.onward G₀ (MarkRoute.active id h z) x.top.2.2.2.2.tuple →
        source h (Decorated.src x.top.2.2.2.2.tuple) ∨ MarkRoute.active id h z (Decorated.src x.top.2.2.2.2.tuple) := by
      intro he
      rcases (MarkRoute.branching id h z (tracks k) x.top.2.2.2.2.tuple).1 he with hs|⟨v,hv,ha⟩
      · exact Or.inl hs
      rw [← Option.some.inj hv] at ha
      exact Or.inr ha
    unfold testIn
    have hv : verifies id h z x.top.2.2.2.2.tuple ↔ (source h (Decorated.src x.top.2.2.2.2.tuple) ∨ MarkRoute.active id h z (Decorated.src x.top.2.2.2.2.tuple)) ∧
      ¬ Band.Route.onward G₀ (MarkRoute.active id h z) x.top.2.2.2.2.tuple := Iff.rfl
    rw [if_congr hv rfl rfl]
    by_cases he : Band.Route.onward G₀ (MarkRoute.active id h z) x.top.2.2.2.2.tuple
    · rcases hu he with hs|hs
      · simp [he,hs,hn hs]
      simp [he,hs,mt hn (not_not.mpr hs)]
    by_cases hs : source h (Decorated.src x.top.2.2.2.2.tuple)
    · simp [he,hs,hn hs]
    simp [he,hs]
  · obtain ⟨_,ht⟩ := H.witness _ T.count_top_pos
    have hr : level P V T.top.1 = V.H + 1 := H.accepted.1.1.1
    rw [ht.tuple] at hr
    exact if_neg fun ⟨_,_,hp⟩ => (hh.trans hr.ge).not_gt hp.1

end VerifierTree
end
end IntervalSums.TurnRead.Physical
