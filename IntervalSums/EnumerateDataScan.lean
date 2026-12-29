/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateDataBits
public import IntervalSums.EnumeratePartial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of all scores held during the rational dynamic program
-/
namespace IntervalSums.Enumerate

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] stateDecEq tagDecEq sourceDecEq

theorem Bits.entry_mono {T : Type} {x : Flow.System.Entry T ℚ}
    {b c : ℕ} (h : Bits.entry b x) (hb : b ≤ c) : Bits.entry c x := by
  cases x with
  | none => trivial
  | some p =>
    obtain ⟨t,q⟩ := p
    exact Bits.mono h hb

namespace Data

def storageBits (n b k i z : ℕ) := tupleBits b k z * ((n+1)*(heightBits b i + 2))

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
local notation "B₀" => storageBits n b k q.data.length (Fintype.card Z)

theorem Size.storage (h : d.Size ε b) (hor : d.Oracle b k q.data.length)
    (hv : ∀ z, Bits b (v z)) (hc : ∀ i a, Bits b (c i a)) :
    letI : DecidablePred (sys).root := u₀
    let sorted := (sys).ordered (tuples j₀ (bits_pos he he') s a).entries
    let f : Decorated.Tuple P X₀ (r₀ : ℝ) (Scale.Rational.Table.height (d.table ε q)) (bits ε) W₀ → ℚ := cost c ((F₀).price m₀)
    ∀ ys, ys <:+ sorted →
      let tab := Counted.scan (sys) f ys
      (∀ u, Bits.entry (B₀) (tab.read u)) ∧ Bits.entry (B₀) tab.answer ∧
        ∀ t, t :: ys <:+ sorted → Bits.entry (B₀) (Counted.offer (sys) f tab t).1 := by
  intro _ _ ys hy
  have hh := scan_storage (bits_pos he he') s a j₀ u₀ _ (h.tuple_bits q hn he he' v c hor hv hc)
    ys hy
  have hb : tupleBits b k (Fintype.card Z) * ((n+1)*((Scale.Rational.Table.height (d.table ε q)) + 2)) ≤ B₀ :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (h.table_le q) _))
  exact ⟨fun u => Bits.entry_mono (hh.1 u) hb,Bits.entry_mono hh.2.1 hb,
    fun t ht => Bits.entry_mono (hh.2.2 t ht) hb⟩

end Data
end IntervalSums.Enumerate
