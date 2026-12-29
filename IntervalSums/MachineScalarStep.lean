/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineOrdRaw
public import IntervalSums.MachineTreeScalar
public import IntervalSums.RationalDP
public import IntervalSums.MachineCatalogSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Emission and exact rational charge of a scalar rule -/
namespace IntervalSums.Machine.ScalarRaw
open TreeDP Protocol
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Request
variable {S A I Z : Type} {n : ℕ} (p : Request S A I Z n)
abbrev Choice := Enumerate.Candidate n p.cache.height (Enumerate.bits p.ε) (Enumerate.depth p.ε) S A
abbrev Label := Protocol.Tag n (Enumerate.depth p.ε)
def linear : Ordinary.Move n A → ℚ
  | .take j a => p.c j a
  | _ => 0
variable [Fintype I] [Nonempty I] [Fintype Z]
def adjustment (s : p.Vertex) : Option p.Label → ℚ
  | none => 0
  | some t => p.fees.price (Enumerate.depth p.ε) s.level.val s.lo.val (s.hi.val+1) t
def total (v : p.Choice) := p.linear v.1.2.1 + p.adjustment v.1.1 v.2.1
end Request

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {t : (i : ι) → Ordinary.Move (n i) (A i)} {s : (i : ι) → (p i).Vertex}
    {v : (i : ι) → (p i).Choice}

theorem order_pt (h : PT R x (fun i => (p i).input))
    (hs : PT R x (fun i => Catalog.state (p i).sk (s i))) :
    PT R x (fun i => field (s i).order) :=
  (hs.ordLevel.countNat.mulNat ((horizon h).addNat (b := fun _ => 1)
    (PT.const h.input _))).addNat (hs.ordHi.countNat.subNat hs.ordLo.countNat)

theorem message_pt {a : (i : ι) → A i → Tape}
    (ht : PT R x (fun i => Catalog.action (a i) (t i))) :
    PT R x (fun i => table mark (marks (a i) (t i))) := by
  apply ht.byMove
  · intro κ ix he
    exact (PT.const (ht.pull ix).input []).eq (by intro j; rw [Function.comp_apply,he]; rfl)
  · intro κ ix he
    exact (PT.const (ht.pull ix).input []).eq (by intro j; rw [Function.comp_apply,he]; rfl)
  · intro κ ix he
    exact (PT.const (ht.pull ix).input []).eq (by intro j; rw [Function.comp_apply,he]; rfl)
  · intro κ ix j b he hj hb
    exact ((hj.pair hb).pair (PT.const hj.input [])).eq
      (by intro u; rw [Function.comp_apply,he]; rfl)

theorem linear_pt (h : PT R x (fun i => (p i).input))
    (ht : PT R x (fun i => Catalog.action (p i).ak (t i))) :
    PT R x (fun i => ratField ((p i).linear (t i))) := by
  apply ht.byMove
  · intro κ ix he
    exact (PT.const (ht.pull ix).input (ratField 0)).eq (by intro j; rw [Function.comp_apply,he]; rfl)
  · intro κ ix he
    exact (PT.const (ht.pull ix).input (ratField 0)).eq (by intro j; rw [Function.comp_apply,he]; rfl)
  · intro κ ix he
    exact (PT.const (ht.pull ix).input (ratField 0)).eq (by intro j; rw [Function.comp_apply,he]; rfl)
  · intro κ ix j b he hj hb
    exact (cost (j := j) (a := b) (h.pull ix) hj hb).eq (by intro u; rw [Function.comp_apply,he]; rfl)

variable [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, Fintype (Z i)]

theorem adjustment_pt {b : (i : ι) → Option (p i).Label} (he : Evaluates p)
    (h : PT R x (fun i => (p i).input))
    (hs : PT R x (fun i => Catalog.state (p i).sk (s i)))
    (hb : PT R x (fun i => Catalog.opt Catalog.tag (b i))) :
    PT R x (fun i => ratField ((p i).adjustment (s i) (b i))) := by
  apply hb.byOption
  · intro κ ix hg
    exact (PT.const (h.pull ix).input (ratField 0)).eq (by intro j; rw [Function.comp_apply,hg]; rfl)
  · intro κ ix t hg ht
    have hu := h.pull ix
    have hz := hs.pull ix
    have hi := hz.ordHi.countNat.addNat (b := fun _ => 1) (PT.const hu.input _)
    have f := PT.priceTag (D := fun j => (p (ix j)).fees) (tag := t)
      (ScalePT.Evaluates.pull he ix) (codes hu) (prices hu)
      (horizon hu) (height hu).countNat (depth hu) hz.ordLevel.countNat hz.ordLo.countNat hi ht
    exact f.eq (by intro j; rw [Function.comp_apply,hg]; rfl)

theorem total_pt (he : Evaluates p) (h : PT R x (fun i => (p i).input))
    (hv : PT R x (fun i => Catalog.candidate (p i).sk (p i).ak (v i))) :
    PT R x (fun i => ratField ((p i).total (v i))) := by
  unfold Catalog.candidate Catalog.base pairKey at hv
  exact (linear_pt h hv.left.right.left).addRat (adjustment_pt he h hv.left.left hv.right.left)

end IntervalSums.Machine.ScalarRaw
