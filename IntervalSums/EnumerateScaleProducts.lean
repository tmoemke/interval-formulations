/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateGapBits
public import IntervalSums.RationalStartup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Intermediate values of scale preparation and rank conversion

The right-to-left pass may inspect any suffix of the ordered scale
table. Its temporary products have a common bound in the original
input size, even before the minimum and maximum are taken.
-/
namespace IntervalSums.Enumerate.Data
open Scale.Rational

variable {b n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {d : Data P} {ε x : ℚ} (q : Input I)

namespace Size
variable (h : d.Size ε b)
include h

theorem scalar_inputs :
    Bits (b+2) (ε/2) ∧ Bits (b+2+4) (ε/2/8) ∧
    Bits (5+(b+2)) (16/(ε/2)) ∧ Bits (20+b) (2^19 / ε) ∧
    Bits (Bits.capBits (b+2)) (d.table ε q).cap := by
  have hh := h.accuracy.div (show Bits 2 2 by constructor <;> decide)
  exact ⟨hh,hh.div (by constructor <;> decide),
    (show Bits 5 16 by constructor <;> decide).div hh,
    (Bits.twoPow 19).div h.accuracy,
    Bits.cap_bits (h.length.trans (Nat.pow_le_pow_right (by decide) (by omega))) hh⟩

theorem sorted_bits (y : ℚ) (hy : y ∈ (d.table ε q).scales) : Bits (b+2) y := by
  change y ∈ ordered (q.data.map d.scale) at hy
  simp only [ordered,Finset.mem_sort,List.mem_toFinset,List.mem_map] at hy
  obtain ⟨i,_,rfl⟩ := hy
  exact (h.scales i).mono (by omega)

theorem suffix_scale_bits (hx : Bits b x) {t : List ℚ}
    (ht : t <:+ (d.table ε q).scales) :
    let T := d.table ε q
    let r := (Counted.pass T.cap x t).1
    Bits (sizeBits b q.data.length) r ∧ Bits (sizeBits b q.data.length) (T.cap * r) := by
  intro T r
  have hp := (h.scalar_inputs q).2.2.2.2
  have ht' : t.length ≤ q.data.length := by
    apply ht.length_le.trans
    change (ordered (q.data.map d.scale)).length ≤ _
    simpa only [List.length_map] using Bits.ordered_length (q.data.map d.scale)
  have hc : Bits ((Bits.capBits (b+2)+(b+2)+(b+2))*q.data.length+1) r := by
    unfold r
    rw [(Counted.pass_spec ..).1]
    exact (Bits.compress_bits hp (hx.mono (by omega : b ≤ b+2))
      (fun y hy => h.sorted_bits q y (ht.subset hy))).mono
        (Nat.succ_le_succ (Nat.mul_le_mul_left _ ht'))
  exact ⟨hc.mono (Nat.le_add_left _ _),hp.mul hc⟩

theorem suffix_product_bits (hx : Bits b x) {s y : ℚ} {t : List ℚ}
    (ht : s::y::t <:+ (d.table ε q).scales) :
    let T := d.table ε q
    let r := (Counted.pass T.cap x (y::t)).1
    Bits ((b+2)+(b+2)) (x/s) ∧ Bits ((b+2)+(b+2)) (y/s) ∧
    Bits (sizeBits b q.data.length) (min T.cap (y/s) * r) := by
  intro T r
  have hp := (h.scalar_inputs q).2.2.2.2
  have hs := h.sorted_bits q s (ht.subset (by simp))
  have hy := h.sorted_bits q y (ht.subset (by simp))
  have h₁ := (hx.mono (by omega : b ≤ b+2)).div hs
  have h₂ := hy.div hs
  have hu := hp.smaller (h₂.mono (by unfold Bits.capBits; omega))
  refine ⟨h₁,h₂,?_⟩
  have ht' : y::t <:+ T.scales := List.IsSuffix.trans (List.suffix_cons _ _) ht
  have hl : (y::t).length ≤ q.data.length := by
    apply ht'.length_le.trans
    change (ordered (q.data.map d.scale)).length ≤ _
    simpa only [List.length_map] using Bits.ordered_length (q.data.map d.scale)
  unfold r
  rw [(Counted.pass_spec ..).1]
  exact hu.mul ((Bits.compress_bits hp (hx.mono (by omega : b ≤ b+2))
    (fun z hz => h.sorted_bits q z (ht'.subset hz))).mono
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ hl)))

theorem transform_bits (hx : Bits b x) :
    let T := d.table ε q
    let a := (Counted.transform T x).1
    Bits (sizeBits b q.data.length) a.1 ∧ a.2.1 ≤ 2^sizeBits b q.data.length ∧
      a.2.2 ≤ sizeBits b q.data.length := by
  intro T a
  unfold a Counted.transform
  dsimp only
  rw [(Counted.pass_spec ..).1]
  have hw := h.scaled q hx
  exact ⟨hw,hw.floor,hw.clog⟩

end Size
end IntervalSums.Enumerate.Data
