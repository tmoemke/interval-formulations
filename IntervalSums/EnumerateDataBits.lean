/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateScaleBits
public import IntervalSums.EnumerateFeeBits
public import IntervalSums.RationalOutput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From rational input size to a bound on every tuple objective

The only external numerical hypothesis concerns the supplied score
oracle. It is tested exclusively in the unit square at rational
arguments whose sizes are polynomial in the table size.
-/
namespace IntervalSums.Enumerate
open Protocol PriceData

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D m b k : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}

theorem PriceData.cost_bits [Fintype Z] (F : PriceData P L w)
    (c : Fin n → A → ℚ) (hc : ∀ i a, Bits b (c i a))
    (hf : ∀ e l u t, Bits k (F.price m e l u t))
    (t : Decorated.Tuple P X δ H D W) :
    Bits ((b+1)+(k+1)) (cost c (F.price m) t) := by
  unfold cost
  apply Bits.add
  · cases Ordinary.move (Decorated.base t) with
    | take i a => exact (hc i a).mono (by omega)
    | _ => exact Bits.zero.mono (by omega)
  cases (Decorated.src t).2 with
  | none => exact Bits.zero.mono (by omega)
  | some _ => exact (hf _ _ _ _).mono (by omega)

namespace Data

def heightBits (b i : ℕ) := b+2 + i * Bits.capBits (b+2)
def sizeBits (b i : ℕ) := Bits.scaleBits (b+2) i
def scoreBits (b i : ℕ) :=
  argumentBits (20+b) (heightBits b i) (sizeBits b i)
def tupleBits (b k z : ℕ) := (b+1) + (priceBits (20+b) b k z + 1)

variable {d : Data P} {ε : ℚ} (q : Input I)

structure Size (d : Data P) (ε : ℚ) (b : ℕ) : Prop where
  length : n ≤ 2^b
  accuracy : Bits b ε
  scales : ∀ i, Bits b (d.scale i)
  letters : ∀ i a, Bits b (d.contribution i a)

def Oracle (d : Data P) (b k i : ℕ) : Prop :=
  ∀ z x y, Bits (scoreBits b i) x → Bits (scoreBits b i) y →
    x ∈ Set.Icc (0:ℚ) 1 → y ∈ Set.Icc (0:ℚ) 1 → Bits k (d.score z x y)

namespace Size
variable (h : d.Size ε b)
include h

theorem depth_le : depth ε ≤ 20+b := by rw [depth_eq]; exact h.accuracy.precision_bits

theorem bits_le : bits ε ≤ 5+(b+2) := by rw [bits_eq]; exact h.accuracy.digits_bits

private theorem length_le : n ≤ 2^(b+2) :=
  h.length.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem half : Bits (b+2) (ε/2) :=
  h.accuracy.div (by constructor <;> decide)

theorem table_le : (d.table ε q).height ≤ heightBits b q.data.length := by
  have hh := Bits.prepared_height (ys:=q.data.map d.scale) h.length_le h.half
  rwa [List.length_map] at hh

theorem scaled {x : ℚ} (hx : Bits b x) :
    Bits (sizeBits b q.data.length) ((d.table ε q).scale x) := by
  have hs : ∀ y ∈ q.data.map d.scale, Bits (b+2) y := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (h.scales i).mono (by omega)
  have he := Bits.prepared_scale h.length_le h.half (hx.mono (by omega)) hs
  rwa [List.length_map] at he

theorem units_le (i : Fin n) (a : A) :
    d.units ε q i a ≤ 2^sizeBits b q.data.length :=
  (h.scaled q (h.letters i a)).floor

theorem sizes_bits (i : I) : Bits (sizeBits b q.data.length) (d.sizes ε q i) :=
  h.scaled q (h.scales i)

variable [Fintype I] [Nonempty I] [Fintype Z]
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (v : Z → ℚ)
    (c : Fin n → A → ℚ)

theorem local_price_bits (hor : d.Oracle b k q.data.length)
    (hv : ∀ z, Bits b (v z)) (e l u : ℕ) (t : Tag n (depth ε)) :
    Bits (priceBits (20+b) b k (Fintype.card Z)) ((d.prices ε q hn he he' v).price (depth ε) e l u t) := by
  let F := d.prices ε q hn he he' v
  have ha : argumentBits (depth ε) (d.prepared ε q hn he he').H (sizeBits b q.data.length) ≤
      scoreBits b q.data.length := by
    have hm := h.depth_le
    have hh := h.table_le q
    change argumentBits _ (d.table ε q).height _ ≤ _
    unfold scoreBits argumentBits estimateBits Full.cap
    gcongr
  have hf : F.Oracle (depth ε) (sizeBits b q.data.length) k :=
    fun z x y hx hy => hor z x y (hx.mono ha) (hy.mono ha)
  have hs : ∀ z, Bits (sizeBits b q.data.length) (F.scale z) :=
    fun z => h.sizes_bits q (d.index z)
  apply (F.price_bits hf hs hv e l u t).mono
  have hm := h.depth_le
  unfold priceBits incomeBits localFeeBits feeBits directionalBits Full.cap
  gcongr

theorem tuple_bits (hor : d.Oracle b k q.data.length)
    (hv : ∀ z, Bits b (v z)) (hc : ∀ i a, Bits b (c i a))
    {W : Decorated.Rules (Tag n (depth ε))}
    (t : Decorated.Tuple P X δ (d.table ε q).height D W) :
    Bits (tupleBits b k (Fintype.card Z)) (cost c ((d.prices ε q hn he he' v).price (depth ε)) t) :=
  (d.prices ε q hn he he' v).cost_bits c hc (h.local_price_bits q hn he he' v hor hv) t

end Size
end Data
end IntervalSums.Enumerate
