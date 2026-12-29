/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateGapBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Unreduced rational arithmetic during the table scan

The two-child case forms the sum of the two stored scores before
adding the price of the current tuple. Both additions are bounded,
as are comparisons of a new offer with a stored answer.
-/
namespace IntervalSums.Enumerate

variable {b : ℕ} {S T : Type}

/-- Any rational available to a single insertion. -/
inductive Operand (tab : Counted.Table S T ℚ) (offer : Flow.System.Entry T ℚ)
    (price : ℚ) : ℚ → Prop where
  | stored {t a} (s : S) (h : tab.read s = some (t,a)) : Operand tab offer price a
  | best {t a} (h : tab.answer = some (t,a)) : Operand tab offer price a
  | proposed {t a} (h : offer = some (t,a)) : Operand tab offer price a
  | current : Operand tab offer price price

theorem Operand.bits {tab : Counted.Table S T ℚ} {offer : Flow.System.Entry T ℚ}
    {price a : ℚ} (h : Operand tab offer price a)
    (hs : ∀ s, Bits.entry b (tab.read s)) (hb : Bits.entry b tab.answer)
    (ho : Bits.entry b offer) (hp : Bits b price) : Bits b a := by
  cases h with
  | stored s he => specialize hs s; rw [he] at hs; exact hs
  | best he => rw [he] at hb; exact hb
  | proposed he => rw [he] at ho; exact ho
  | current => exact hp

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] stateDecEq tagDecEq sourceDecEq

namespace Data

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

theorem Size.scan_products (h : d.Size ε b) (hor : d.Oracle b k q.data.length)
    (hv : ∀ z, Bits b (v z)) (hc : ∀ i a, Bits b (c i a)) :
    letI : DecidablePred (sys).root := u₀
    let sorted := (sys).ordered (tuples j₀ (bits_pos he he') s a).entries
    let f : Decorated.Tuple P X₀ (r₀ : ℝ) (Scale.Rational.Table.height (d.table ε q)) (bits ε) W₀ → ℚ := cost c ((F₀).price m₀)
    ∀ ys, ys <:+ sorted →
      let tab := Counted.scan (sys) f ys
      ∀ t, t :: ys <:+ sorted →
        let available := Operand tab (Counted.offer (sys) f tab t).1 (f t)
        ∀ x y, available x → available y →
          Products (B₀+B₀) x y ∧ Bits (B₀+B₀) (x+y) ∧
          Products (B₀+(B₀+B₀)) (f t) (x+y) := by
  intro _ _ ys hy tab t ht available x y hx hy'
  have hu := h.storage q hn he he' s a v c hor hv hc ys hy
  have hp := h.tuple_bits q hn he he' v c hor hv hc t
  have hb : tupleBits b k (Fintype.card Z) ≤ B₀ :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have he := hp.mono hb
  have ha := hx.bits hu.1 hu.2.1 (hu.2.2 t ht) he
  have hd := hy'.bits hu.1 hu.2.1 (hu.2.2 t ht) he
  exact ⟨ha.products hd,ha.add hd,he.products (ha.add hd)⟩

end Data
end IntervalSums.Enumerate
