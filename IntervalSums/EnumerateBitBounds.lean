/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateDataScan
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Polynomial bounds on the bit budgets of the rational dynamic program
-/
namespace IntervalSums.Enumerate.Data
open PriceData

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {R n b i z k d : ℕ}

theorem size_within (hR : 1024 ≤ R) (hb : b ≤ R) (hi : i ≤ R) :
    Within R (sizeBits b i) 50 := by
  unfold sizeBits Bits.scaleBits Bits.capBits
  bound_poly

theorem height_within (hR : 1024 ≤ R) (hb : b ≤ R) (hi : i ≤ R) :
    Within R (heightBits b i) 50 := by
  unfold heightBits Bits.capBits
  bound_poly

theorem score_within (hR : 1024 ≤ R) (hb : b ≤ R) (hi : i ≤ R) :
    Within R (scoreBits b i) 500 := by
  have hs := size_within hR hb hi
  have hh := height_within hR hb hi
  unfold scoreBits argumentBits estimateBits Full.cap
  bound_poly

theorem storage_within (hR : 1024 ≤ R) (hn : n ≤ R) (hb : b ≤ R) (hi : i ≤ R)
    (hz : z ≤ R) (hk : Within R k d) :
    Within R (storageBits n b k i z) (d+500) := by
  have hh := height_within hR hb hi
  have r : 2 ≤ R := by omega
  have num (j : ℕ) (hj : j ≤ 1024) : Within R j 1 := Within.one (hj.trans hR)
  have a1 := num 1 (by decide)
  have a2 := num 2 (by decide)
  have bb := Within.one hb
  have zz := Within.one hz
  have mm := Within.add r (num 20 (by decide)) bb
  have m1 := Within.add r mm a1
  have cap := Within.mul a2 m1
  have k4 := Within.add r (Within.mul (num 4 (by decide)) hk) a1
  have k96 := Within.add r (Within.mul (num 96 (by decide)) k4) a1
  have inc := Within.add r (Within.mul zz (Within.add r bb
    (Within.add r (Within.mul cap k96) a1))) a1
  have dr := Within.add r (Within.mul cap (Within.add r (Within.add r cap a1) m1)) a1
  have fee := Within.add r (num 7 (by decide)) (Within.add r
    (Within.add r (Within.add r a1 m1) dr) dr)
  have loc := Within.add r (Within.mul zz (Within.add r bb fee)) a1
  have tup := Within.add r (Within.add r bb a1) (Within.add r (Within.add r inc loc) a1)
  have nodes := Within.mul (Within.add r (Within.one hn) a1) (Within.add r hh a2)
  exact Within.raise r (Within.mul tup nodes) (by omega)

end IntervalSums.Enumerate.Data
