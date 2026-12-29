/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Storage of every entry and discarded offer

The score oracle bound is only needed on rational arguments
in the unit square at the proved finite precision.
-/
namespace IntervalSums.Enumerate.Data

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
attribute [local instance] stateDecEq tagDecEq sourceDecEq

variable {n b k : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] [Fintype Z]
    {P : Instance n A S I Z} {d : Data P} {ε : ℚ} (q : Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : Input S) (a : Input A)
    (v : Z → ℚ) (c : Fin n → A → ℚ)
    [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

local notation "F₀" => d.prices ε q hn he he' v
local notation "m₀" => depth ε
local notation "X₀" => d.units ε q
local notation "r₀" => (ε/2/8:ℚ)
local notation "W₀" => localRules P (Prepared.L (d.prepared ε q hn he he')) (fun z => v z) (m₀) (PriceData.field (F₀) m₀)
local notation "sys" => Decorated.grammar P X₀ (r₀ : ℝ) (Scale.Rational.Table.height (d.table ε q)) (bits ε) W₀
local notation "j₀" => Coordinates.judge (D:=bits ε) (PriceData.coords (F₀)) X₀ r₀ m₀ (PriceData.field (F₀) m₀)
local notation "u₀" => roots (D:=bits ε) X₀ r₀ m₀ (PriceData.field (F₀) m₀)

def Storage (B : ℕ) : Prop :=
    letI : DecidablePred (sys).root := u₀
    let sorted := (sys).ordered (tuples j₀ (bits_pos he he') s a).entries
    let f : Decorated.Tuple P X₀ (r₀ : ℝ) (Scale.Rational.Table.height (d.table ε q)) (bits ε) W₀ → ℚ := cost c ((F₀).price m₀)
    ∀ ys, ys <:+ sorted →
      let tab := Counted.scan (sys) f ys
      (∀ u, Bits.entry B (tab.read u)) ∧ Bits.entry B tab.answer ∧
        ∀ t, t :: ys <:+ sorted → Bits.entry B (Counted.offer (sys) f tab t).1

theorem Size.fits (h : d.Size ε b) (hor : d.Oracle b k q.data.length)
    (hv : ∀ z, Bits b (v z)) (hc : ∀ i a, Bits b (c i a)) {B : ℕ}
    (hb : storageBits n b k q.data.length (Fintype.card Z) ≤ B) :
    Storage (d:=d) (ε:=ε) q hn he he' s a v c B := by
  unfold Storage
  intro _ _ ys hy
  have hh := h.storage q hn he he' s a v c hor hv hc ys hy
  exact ⟨fun u => Bits.entry_mono (hh.1 u) hb,Bits.entry_mono hh.2.1 hb,
    fun t ht => Bits.entry_mono (hh.2.2 t ht) hb⟩

end IntervalSums.Enumerate.Data

