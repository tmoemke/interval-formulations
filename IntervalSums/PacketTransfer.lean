/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPartition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading and paying for a child's list

The parent's slots on one side are in the order of the edge. At the
child this is the image of the sum of the copied and fresh positions
under `Lengths.order`. A slot payment can therefore be computed solely
from the child, even if the score was chosen using its whole subtree.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private theorem avg_order {n n' : ℕ} {Y : Type} [Fintype Y] (e : Y ≃ Fin n')
    (hn : n = n') (f : Y → ℝ) (pay : Fin n → ℝ)
    (hp : ∀ i, pay i = if h : i.val < n' then f (e.symm ⟨i.val,h⟩) else 0) :
    (Law.uniform (Fin n)).avg pay = (Law.uniform Y).avg f := by
  subst n'
  rw [Law.uniform_avg,Law.uniform_avg,Fintype.card_congr e.symm]
  congr 1
  apply Fintype.sum_equiv e.symm
  intro i
  rw [hp,dif_pos i.isLt]

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

namespace Packet
variable (a : Packet P V hε hε' μ hμ weighted hn α raw W) (w : Z → ℝ) (r : a.Roles)

abbrev resolution := q (distances P V m a.tuple) (level P V a.tuple) r.val
abbrev Mark := Draw.PairMarked (Option Z) (a.resolution r) r.val.2.2.val
abbrev Inputs := Lengths.Chosen (a.resolution r) r.val.1.val r.val.2.2.val ⊕
  Lengths.Fresh (a.resolution r) r.val.1.val r.val.2.2.val
abbrev order := Lengths.order (a.resolution r) r.val.1.val r.val.2.2.val
abbrev Children := Child (a.resolution r) r.val.1.val r.val.2.2.val
abbrev Places := Place (a.resolution r) r.val.1.val r.val.2.2.val

def readScore (f : a.Mark r → ℝ) (i : ℕ) :=
  if h : i < slots (a.resolution r) r.val.1.val r.val.2.2.val then
    f ((a.records r).source ((a.order r).symm ⟨i,h⟩)) else 0

def sourcePay (f : a.Mark r → ℝ) :=
  a.total w r.val * (Law.uniform (a.Inputs r)).avg (fun i => f ((a.records r).source i))

def sidePay (pay : a.Places r → ℝ) :=
  a.total w r.val * (a.sides w r).avg (fun b =>
    (Law.uniform (a.Children r b)).avg fun i => pay ⟨b,i⟩)

end Packet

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

def childRole : (kidP).Roles :=
  ⟨(r.next hr).val,ht.child_active hu b he hl r hr⟩

local notation "childR" => ht.childRole hu b he hl r hr

theorem child_match :
    Envelope.Matched
      (((topP).schedule weight).portGate (topP).tuple r.val (Wire.side b))
      (((kidP).schedule weight).portGate (kidP).tuple (childR).val .source)
      (fun i : (topP).Children r b => ((topP).records r).children ⟨b,i⟩)
      (((kidP).records (childR)).source ∘ ((kidP).order (childR)).symm) := by
  have H := ht.join_matched hu b he (ht.incoming_child hu b he hl r hr)
  cases b <;> exact H

theorem child_length :
    slots ((topP).resolution r) (r.val.1.val+1) r.val.2.2.val =
    slots ((kidP).resolution (childR)) (childR).val.1.val (childR).val.2.2.val := by
  obtain ⟨_,hg,ha⟩ := port_inherited hk (carries k) ht.packet_occurs (Wire.side b)
    (ht.join_port hu b he) (ht.child_labeled hu b he hl) (by cases b <;> intro h <;> cases h)
  have hc : common (distances P V m (topP).tuple) (level P V (topP).tuple) r.val =
      common (distances P V m (kidP).tuple) (level P V (kidP).tuple) (childR).val := by
    change level P V (topP).tuple = level P V (kidP).tuple + 1 at hg
    exact (congrArg (fun j => common (distances P V m (topP).tuple) j r.val) hg).trans
      (common_parent ha (r.next hr))
  unfold Packet.resolution q
  rw [hc]
  rfl

theorem child_slot (hw : (kidP).total weight (childR).val ≠ 0)
    (i : (topP).Children r b) (j : (kidP).Inputs (childR))
    (hij : i.val = ((kidP).order (childR) j).val) :
    HEq (((topP).records r).children ⟨b,i⟩) (((kidP).records (childR)).source j) := by
  have hg := Bool.eq_true_of_not_eq_false
    (fun h => hw ((ht.child_zero hu b he hl r hr).mpr h))
  have hs := (ht.child_match hu b he hl r hr).item hg i ((kidP).order (childR) j) hij
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hs

theorem child_average (f : (kidP).Mark (childR) → ℝ)
    (pay : (topP).Places r → ℝ)
    (hp : ∀ i, pay ⟨b,i⟩ = (kidP).readScore (childR) f i.val) :
    (Law.uniform ((topP).Children r b)).avg (fun i => pay ⟨b,i⟩) =
      (Law.uniform ((kidP).Inputs (childR))).avg
        (fun j => f (((kidP).records (childR)).source j)) :=
  avg_order ((kidP).order (childR)) (ht.child_length hu b he hl r hr) _ _ hp

theorem child_read (hw : (kidP).total weight (childR).val ≠ 0)
    (f : (kidP).Mark (childR) → ℝ) (i : (topP).Children r b) :
    ∃ z, HEq (((topP).records r).children ⟨b,i⟩) z ∧
      (kidP).readScore (childR) f i.val = f z := by
  have hn := lt_of_lt_of_eq i.isLt (ht.child_length hu b he hl r hr)
  let j := ((kidP).order (childR)).symm ⟨i.val,hn⟩
  refine ⟨((kidP).records (childR)).source j,ht.child_slot hu b he hl r hr hw i j ?_,?_⟩
  · simp only [j,Equiv.apply_symm_apply]
  · unfold Packet.readScore
    rw [dif_pos hn]

theorem child_read_score (hw : (kidP).total weight (childR).val ≠ 0)
    (f : (kidP).Mark (childR) → ℝ) (g : (topP).Mark r → ℝ)
    (score : ∀ a z, HEq a z → f z = g a) (i : (topP).Children r b) :
    (kidP).readScore (childR) f i.val = g (((topP).records r).children ⟨b,i⟩) := by
  obtain ⟨z,hz,hf⟩ := ht.child_read hu b he hl r hr hw f i
  exact hf.trans (score _ _ hz)

/-- Only positive-mass sides need a payment rule. -/
theorem child_payment (f : (kidP).Mark (childR) → ℝ)
    (pay : (topP).Places r → ℝ)
    (hp : (kidP).total weight (childR).val ≠ 0 →
      ∀ i, pay ⟨b,i⟩ = (kidP).readScore (childR) f i.val) :
    (kidP).total weight (childR).val *
        (Law.uniform ((topP).Children r b)).avg (fun i => pay ⟨b,i⟩) =
      (kidP).sourcePay weight (childR) f := by
  unfold Packet.sourcePay
  by_cases hw : (kidP).total weight (childR).val = 0
  · simp only [hw,zero_mul]
  · exact congrArg (_ * ·) (ht.child_average hu b he hl r hr f pay (hp hw))

variable (left : t.port .left = u.port .source)

local notation "leftR" => ht.childRole hu false left hl r hr

theorem unary_payment (right : t.port .right = none) (f : (kidP).Mark (leftR) → ℝ)
    (pay : (topP).Places r → ℝ)
    (hp : (kidP).total weight (leftR).val ≠ 0 →
      ∀ i, pay ⟨false,i⟩ = (kidP).readScore (leftR) f i.val) :
    (topP).sidePay weight r pay = (kidP).sourcePay weight (leftR) f :=
  (ht.weighted_unary hu hl r hr left right
    (fun c => (Law.uniform ((topP).Children r c)).avg (fun i => pay ⟨c,i⟩))).trans
      (ht.child_payment hu false left hl r hr f pay hp)

variable {z : Samples P V} {w : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (hw : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe z w)
    (right : t.port .right = w.port .source)

local notation "rightP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd w)))
local notation "rightR" => ht.childRole hw true right hl r hr

theorem split_payment (f : (kidP).Mark (leftR) → ℝ) (g : (rightP).Mark (rightR) → ℝ)
    (pay : (topP).Places r → ℝ)
    (hp : (kidP).total weight (leftR).val ≠ 0 →
      ∀ i, pay ⟨false,i⟩ = (kidP).readScore (leftR) f i.val)
    (hp' : (rightP).total weight (rightR).val ≠ 0 →
      ∀ i, pay ⟨true,i⟩ = (rightP).readScore (rightR) g i.val) :
    (topP).sidePay weight r pay =
      (kidP).sourcePay weight (leftR) f + (rightP).sourcePay weight (rightR) g :=
  (ht.weighted_split hu hl r hr hw left right
    (fun c => (Law.uniform ((topP).Children r c)).avg (fun i => pay ⟨c,i⟩))).trans
      (congrArg₂ (· + ·) (ht.child_payment hu false left hl r hr f pay hp)
        (ht.child_payment hw true right hl r hr g pay hp'))

end PacketWitness
end
end IntervalSums.TurnRead.Physical
