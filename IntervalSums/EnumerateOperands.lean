/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateScaleProducts
public import IntervalSums.EnumerateScanProducts
public import IntervalSums.EnumerateGridProducts
public import IntervalSums.EnumerateLabelBits
public import IntervalSums.EnumerateCached

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common polynomial budget for the numerical routines

The storage term allows the two partial objective additions. The
other terms cover the scale table, the score oracle, routing fields,
the ordinary gap tests and the grid comparisons. This budget measures
the bits of a number, separately from the number of DP visits.
-/
namespace IntervalSums.Enumerate.Data

variable {n b k i z R d m H : ℕ}

def operandBits (n b k i z : ℕ) :=
  32+b+4*k + sizeBits b i + heightBits b i + scoreBits b i + gapBits b i +
    gridBits b z (20+b) + indexBits (heightBits b i) (20+b) + 3*storageBits n b k i z

theorem operands_within (hR : 1024 ≤ R) (hn : n ≤ R) (hb : b ≤ R) (hi : i ≤ R)
    (hz : z ≤ R) (hk : Within R k d) :
    Within R (operandBits n b k i z) (d+530) := by
  have hr : 2 ≤ R := by omega
  have h₀ : Within R (32+b+4*k) (d+6) := by bound_poly
  have hh := height_within hR hb hi
  have hs := size_within hR hb hi
  have hq := score_within hR hb hi
  have hg := gap_within hR hb hi
  have hc := grid_within hR hb hz (le_refl (20+b))
  have ha := index_within hR hb hh (le_refl (20+b))
  have h₁ := storage_within hR hn hb hi hz hk
  have ht := Within.mul (Within.one (show 3 ≤ R by omega)) h₁
  have join {x y j l : ℕ} (a : Within R x j) (c : Within R y l) :
      Within R (x+y) (max j l + 1) := by
    have ax := Within.raise hr a (le_max_left j l)
    have cy := Within.raise hr c (le_max_right j l)
    unfold Within at ax cy ⊢
    rw [pow_succ]
    apply (Nat.add_le_add ax cy).trans
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hr
  have h := join (join (join (join (join (join (join h₀ hs) hh) hq) hg) hc) ha) ht
  exact Within.raise hr h (by omega)

theorem product_within (hR : 1024 ≤ R) (hn : n ≤ R) (hb : b ≤ R) (hi : i ≤ R)
    (hz : z ≤ R) (hk : Within R k d) :
    Within R (operandBits n b k i z + operandBits n b k i z) (d+531) := by
  have hp := operands_within hR hn hb hi hz hk
  unfold Within at hp ⊢
  rw [← Nat.mul_two,show d+531 = d+530+1 by omega,pow_succ]
  exact Nat.mul_le_mul hp (by omega)

theorem operands_cover (n b k i z : ℕ) (hm : m ≤ 20+b) (hh : H ≤ heightBits b i) :
    let a := operandBits n b k i z
    20+b ≤ a ∧ 4*k ≤ a ∧ sizeBits b i ≤ a ∧ scoreBits b i ≤ a ∧
    gapBits b i ≤ a ∧ H+(5+(b+2))+2 ≤ a ∧
    gridBits b z m ≤ a ∧ indexBits H m ≤ a ∧ 3*storageBits n b k i z ≤ a := by
  have hc : gridBits b z m ≤ gridBits b z (20+b) := by
    unfold gridBits gridBase resolutionBits Full.cap
    gcongr
  have ht : indexBits H m ≤ indexBits (heightBits b i) (20+b) := by
    unfold indexBits Full.cap
    gcongr
  unfold operandBits
  dsimp only
  omega

end IntervalSums.Enumerate.Data
