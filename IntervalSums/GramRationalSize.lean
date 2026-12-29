/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalCert
public import IntervalSums.EnumerateScaleBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the rational two-root grid

The number of possible terminal paths depends on the physical length,
even when the scale reduction or a weight has a very large denominator.
The mesh exponent is bounded independently of the moment parameter.
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Upper Upper.NamedKey.ExpandedPositions RankData Enumerate

variable {b n H m f : ℕ} {I : Type} [Fintype I]

theorem rootDepth_le (E : Heights n I H) (h : ℕ) (T : ℕ → ℚ)
    (hT : ∀ i, (T i : ℝ) = E.T h i) (hn : 0 < n) (l u r s : ℕ)
    (hu : u ≤ n+1) (hs : s ≤ n+1) :
    rootDepth T l u r s ≤ Nat.clog 2 (5*n) := by
  have ht := (E.separated h).strict.monotone
  have he (v z : ℕ) (hv : v ≤ n+1) : T v - T z ≤ (5*n:ℕ) := by
    rw [← Rat.cast_le (K:=ℝ),Rat.cast_sub,hT,hT]
    have hz := ht (Nat.zero_le z)
    rw [E.start] at hz
    push_cast
    exact (sub_le_self _ hz).trans ((ht hv).trans (E.stop h hn))
  apply Nat.clog_mono_right
  exact Nat.ceil_le.mpr (max_le (he u l hu) (he s r hs))

theorem rootWidth_le (E : Heights n I H) (h : ℕ) (T : ℕ → ℚ)
    (hT : ∀ i, (T i : ℝ) = E.T h i) (hn : 0 < n) (l u r s : ℕ)
    (hu : u ≤ n+1) (hs : s ≤ n+1) :
    2 ^ rootDepth T l u r s ≤ 10*n := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    (rootDepth_le E h T hT hn l u r s hu hs)).trans ?_
  have h₀ : 1 < 5*n := by omega
  have hp := Nat.clog_pos (by decide : 1 < 2) h₀
  have he := Nat.pow_pred_clog_lt_self 2 h₀
  rw [Nat.pred_eq_sub_one] at he
  rw [show Nat.clog 2 (5*n) = Nat.clog 2 (5*n) - 1 + 1 by omega, pow_succ]
  omega

theorem rootCell_bits {y : ℚ} (hy : Bits b y) (f : ℕ) :
    Bits (b+(f+1)+1+(f+1)) (rootCell y f).lo ∧
    Bits (f+2) (rootCell y f).width :=
  ⟨(Bits.nat (hy.div (Bits.twoPow f)).floor).mul (Bits.twoPow f),Bits.twoPow (f+1)⟩

theorem mesh_bits (d : Fin (Full.cap m)) (M f : ℕ) : Bits (f+1) (mesh d M f) :=
  (Bits.twoPow _).mono (Nat.succ_le_succ (Nat.sub_le ..))

theorem boundary_bits {y v : ℚ} (hy : Bits b y) (hv : Bits b v)
    (d : Fin (Full.cap m)) (M f : ℕ) :
    let o := (rootCell y f).lo
    let g := mesh d M f
    Bits (3*b+6*f+10) (boundary o g v) ∧
    Bits (3*b+7*f+11) (boundary o g v + g) := by
  intro o g
  have ho := (rootCell_bits hy f).1
  have hg := mesh_bits d M f
  have hu := Bits.nat (((hv.sub ho).div hg).floor)
  have he : Bits (3*b+6*f+10) (boundary o g v) := (ho.add (hu.mul hg)).mono (by omega)
  exact ⟨he,(he.add hg).mono (by omega)⟩

end IntervalSums.Signed.Gram.Raw
