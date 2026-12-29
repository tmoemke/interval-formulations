/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketTransferDraw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical addresses of selected slots

At a nonzero group every selected side has positive mass. Every
slot of the saved source array, including each fresh slot, is an
address served by the group on the physical interval of this node.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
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

namespace PacketWitness

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x y : Samples P V} {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
    (hu : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe y u)
    (b : Bool) (he : t.port (Wire.side b) = u.port .source)
    (hl : 0 < level P V t.2.2.2.2.tuple)
    (r : t.2.2.2.2.Roles) (hr : t.2.2.2.2.More r)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kidP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))

local notation "sched" => Packet.schedule (topP) weight
local notation "cpos" => Lengths.Chosen (Packet.resolution (topP) r) (Fin.val (Prod.fst (Subtype.val r)))
  (Fin.val (Prod.snd (Prod.snd (Subtype.val r))))

include ht

theorem role_drawn :
    Drawn (Draw.experiment (I := cpos) (C := Lengths.Fresh ((topP).resolution r)
      r.val.1.val r.val.2.2.val) ((topP).sides weight r) ((sched).portν (topP).tuple r.val)
      ((topP).resolution r) r.val.1.val r.val.2.2.val) ((topP).draw r) :=
  ht.positive.coord r

theorem selector_drawn (i : cpos) :
    Drawn ((topP).sides weight r) ((((topP).draw r).sel i).1) :=
  (ht.role_drawn r).experiment.1 i

theorem selector_gate (hp : (topP).total weight r.val ≠ 0) (i : cpos) :
    (sched).portGate (topP).tuple r.val (Wire.side (((topP).draw r).sel i).1) = true := by
  have hw : 0 < (topP).total weight r.val :=
    lt_of_le_of_ne (PairAddress.total_nonneg _ _ _) hp.symm
  exact (ht.selector_drawn r i).property ((sched).side_support _ _ hw)

theorem selector_positive (hp : (topP).total weight r.val ≠ 0) (i : cpos) :
    0 < (topP).sideTotal weight r.val (((topP).draw r).sel i).1 :=
  ((sched).port_gate_iff _ _ _).mp (ht.selector_gate r hp i)

theorem source_drawn (i : (topP).Inputs r) :
    Drawn ((sched).address (src (topP).tuple) r.val) (((topP).records r).source i).1 := by
  have hd := (ht.role_drawn r).experiment.2.2 i
  have he : (((topP).records r).source i).1 = ((topP).draw r).parent i := by
    rw [ht.truth]
    rfl
  rw [he]
  exact hd.changeLaw ((sched).port_bind_avg _ _ ht.packet_occurs)

theorem source_address (hs : (src (topP).tuple).2 ≠ none)
    (hp : (topP).total weight r.val ≠ 0) (i : (topP).Inputs r) :
    ∃ z, (sched).serves (src (topP).tuple) r.val z ∧ some z = (((topP).records r).source i).1 := by
  have hw : 0 < (topP).total weight r.val :=
    lt_of_le_of_ne (PairAddress.total_nonneg _ _ _) hp.symm
  have h := ((sched).live_iff (src (topP).tuple) r.val).mpr ⟨r.property,hs,hw⟩
  exact (ht.source_drawn r i).property ((sched).support _ ⟨r.val,h⟩)

theorem copied_tied (i : cpos) :
    ((topP).records r).source (.inl i) =
      ((topP).records r).children (((topP).draw r).sel i) := by
  rw [ht.truth]
  unfold Parallel.truth
  exact Draw.pair_tied _ _ _ _ _ _ _ _ _

local notation "childR" => ht.childRole hu b he hl r hr

theorem selector_child (hp : (topP).total weight r.val ≠ 0)
    (i : cpos) (hb : (((topP).draw r).sel i).1 = b) :
    0 < (kidP).total weight (childR).val := by
  have h := ht.selector_positive r hp i
  rw [hb,ht.restricted_child hu b he hl r hr] at h
  exact h

theorem child_address (hp : (kidP).total weight (childR).val ≠ 0)
    (i : (kidP).Inputs (childR)) :
    ∃ z, ((kidP).schedule weight).serves (src (kidP).tuple) (childR).val z ∧
      some z = (((kidP).records (childR)).source i).1 :=
  hu.source_address (childR) (ht.child_labeled hu b he hl) hp i

theorem copied_address (hp : (topP).total weight r.val ≠ 0)
    (i : cpos) (hb : (((topP).draw r).sel i).1 = b) :
    ∃ z, ((kidP).schedule weight).serves (src (kidP).tuple) (childR).val z ∧
      some z = (((topP).records r).source (.inl i)).1 := by
  have hc := ht.selector_child hu b he hl r hr hp i hb
  have hs := ht.child_labeled hu b he hl
  have hv := (((kidP).schedule weight).live_iff (src (kidP).tuple) (childR).val).mpr
    ⟨(childR).property,hs,hc⟩
  have hd := (ht.role_drawn r).experiment.2.1 (((topP).draw r).sel i)
  rw [hb] at hd
  have ha := ht.child_law hu b he hl r hr
  change (sched).portν (topP).tuple r.val b = _ at ha
  rw [ha] at hd
  have h := hd.property (((kidP).schedule weight).support _ ⟨(childR).val,hv⟩)
  rw [ht.truth]
  exact h

theorem copied_read (hp : (topP).total weight r.val ≠ 0)
    (i : cpos) (hb : (((topP).draw r).sel i).1 = b) (f : (kidP).Mark (childR) → ℝ) :
    ∃ z, HEq (((topP).records r).source (.inl i)) z ∧
      (kidP).readScore (childR) f (((topP).draw r).sel i).2.val = f z := by
  subst b
  rw [ht.copied_tied r i]
  exact ht.child_read hu _ he hl r hr (ht.selector_child hu _ he hl r hr hp i rfl).ne'
    f (((topP).draw r).sel i).2

end PacketWitness
end
end IntervalSums.TurnRead.Physical
