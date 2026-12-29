/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateBitBounds
public import IntervalSums.EnumerateProducts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arithmetic at ordinary transitions

Bounds cover every pair of proposed gaps, even a failed split.
The precision of the truncated leading bits need not bound the
magnitudes of distances. The table height controls these separately.
-/
namespace IntervalSums.Enumerate
open Truncation

variable {b n H D : ℕ} {S A I Z : Type} {P : Instance n A S I Z}

theorem Gap.code_bits (p : Gap.Code D H) : Gap.value p < 2^(D+H+1) := by
  rw [Nat.add_assoc,pow_add]
  apply (Nat.mul_lt_mul_of_pos_right p.2.isLt (Nat.two_pow_pos p.1.val)).trans_le
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.1.isLt))

theorem Gap.stored_lt (g : Ordinary.Gap D H) : g.val < 2^(H+1) := by
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp g.property
  rw [← he]
  exact (tau_le _ _).trans_lt (Finset.mem_range.mp hv)

theorem Gap.extend_bits (g : Ordinary.Gap D H) {e : ℕ} (he : e ≤ H+1) :
    let v := 2^e + g.val
    v < 2^(H+2) ∧ Nat.log 2 v < H+2 ∧ shift D v ≤ H+2 ∧
      2^shift D v ≤ 2^(H+2) ∧ tau D v < 2^(H+2) := by
  intro v
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hv : v < 2^(H+2) := by
    rw [pow_succ]
    have := Gap.stored_lt g
    unfold v
    omega
  have hz : v ≠ 0 := (Nat.add_pos_left (Nat.two_pow_pos e) _).ne'
  have hh := Nat.log_lt_of_lt_pow hz hv
  have hs : shift D v ≤ H+2 := by unfold shift; omega
  exact ⟨hv,hh,hs,Nat.pow_le_pow_right (by decide) hs,(tau_le D v).trans_lt hv⟩

theorem state_order_lt (u : Ordinary.State n H D S) :
    u.order < (H+2)*(n+1) := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (n+1) u.level.isLt)
  rw [Ordinary.State.order,Nat.succ_mul]
  omega

namespace Data
variable {d : Data P} {ε : ℚ} (q : Input I)

def splitBits (b i : ℕ) := 1 + ((b+2)+4) + (1+(heightBits b i+2)+(heightBits b i+2))
def gapBits (b i : ℕ) := sizeBits b i + 1 + splitBits b i

theorem gap_within {R i : ℕ} (hR : 1024 ≤ R) (hb : b ≤ R) (hi : i ≤ R) :
    Within R (gapBits b i) 300 := by
  have hh := height_within hR hb hi
  have hs := size_within hR hb hi
  unfold gapBits splitBits
  bound_poly

theorem Size.gap_arithmetic (h : d.Size ε b) (i : Fin n) (a : A)
    (u v : Ordinary.Gap D (d.table ε q).height) :
    let x := d.units ε q i a
    let r := (1+ε/2/8) * ((1:ℚ) + u.val + v.val)
    1 + u.val + v.val ≤ 2^(heightBits b q.data.length+2) ∧
    Bits (sizeBits b q.data.length+1) x ∧ Bits (splitBits b q.data.length) r ∧
    Products (gapBits b q.data.length) x r := by
  intro x r
  have hh (g : Ordinary.Gap D (d.table ε q).height) :
      g.val < 2^(heightBits b q.data.length+1) :=
    (Gap.stored_lt g).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (h.table_le q)))
  have ha := Bits.nat (h.units_le q i a)
  have he := (h.accuracy.div (show Bits 2 2 by constructor <;> decide)).div
    (show Bits 4 8 by constructor <;> decide)
  have hr := (Bits.one.add he).mul
    ((Bits.one.add (Bits.nat (hh u).le)).add (Bits.nat (hh v).le))
  refine ⟨?_,ha,hr,ha.products hr⟩
  rw [pow_succ]
  have hu := hh u
  have hv := hh v
  omega

end Data
end IntervalSums.Enumerate
