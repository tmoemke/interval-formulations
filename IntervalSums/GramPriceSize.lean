/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramResources
public import IntervalSums.GramInput
public import IntervalSums.EnumerateBitBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational price tables at the requested accuracy

The grammar uses the supplied tolerance without halving it. Its
transformed scales and queries fit in the precision budgets already
used by the rational solver.
-/

namespace IntervalSums.Signed.Gram

open Enumerate Scale.Rational

variable {n b c B m : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {μ : I → ℝ}

namespace Input

variable (d : Input P μ) (ε : ℚ) (q : Enumerate.Input I)

theorem scale_bits (hb : d.toData.Size ε b) {x : ℚ} (hx : Bits b x) :
    Bits (Bits.scaleBits b (Fintype.card I)) ((d.plan ε q).scale x) := by
  have hs : ∀ y ∈ q.data.map d.scale, Bits b y := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact hb.scales i
  have hr := Bits.prepared_scale hb.length hb.accuracy hx hs
  rwa [List.length_map,show q.data.length = Fintype.card I from q.read.length] at hr

theorem units_le (hb : d.toData.Size ε b) (i : Fin n) (a : A) :
    d.units ε q i a ≤ 2^Bits.scaleBits b (Fintype.card I) :=
  (d.scale_bits ε q hb (hb.letters i a)).floor

variable {V : Scale.Reduction n (Scale.scales P) (ε:ℝ)} (h : Matches (d.plan ε q) V)
include h

theorem prices_bits (hb : d.toData.Size ε b) (z : Z) :
    Bits (Bits.scaleBits b (Fintype.card I)) ((d.prices ε q h).scale z) :=
  d.scale_bits ε q hb (hb.scales (d.index z))

theorem plan_height (hb : d.toData.Size ε b) :
    V.H ≤ Data.heightBits b (Fintype.card I) := by
  have hh := Bits.prepared_height (ys := q.data.map d.scale) hb.length hb.accuracy
  rw [List.length_map,show q.data.length = Fintype.card I from q.read.length] at hh
  rw [← h.height]
  apply hh.trans
  unfold Data.heightBits Bits.capBits
  gcongr <;> omega

theorem prices_oracle (he : 0 < ε) (he' : ε ≤ 1) (hb : d.toData.Size ε b)
    (ho : d.toData.Oracle b c (Fintype.card I)) :
    (d.prices ε q h).Oracle (Upper.height 17 (1/(ε:ℝ)))
      (Bits.scaleBits b (Fintype.card I)) c := by
  have hm := (Grammar.height_le_exponent (by exact_mod_cast he : (0:ℝ) < ε)
    (by exact_mod_cast he')).trans hb.accuracy.precision_bits
  have hh := d.plan_height ε q h hb
  have ha : PriceData.argumentBits (Upper.height 17 (1/(ε:ℝ))) V.H
      (Bits.scaleBits b (Fintype.card I)) ≤ Data.scoreBits b (Fintype.card I) := by
    unfold Data.scoreBits PriceData.argumentBits PriceData.estimateBits Full.cap
    unfold Data.sizeBits Bits.scaleBits Bits.capBits
    gcongr <;> omega
  exact fun z x y hx hy => ho z x y (hx.mono ha) (hy.mono ha)

end Input

namespace Grammar.Resources
variable [Fintype S] [Fintype A] [Fintype Z]
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε} (a : Resources B P V m)
include a

theorem scale_within (hb : b ≤ B) :
    Within B (Bits.scaleBits b (Fintype.card I)) 50 := by
  apply le_trans _ (Data.size_within a.large hb a.inputs)
  unfold Data.sizeBits Bits.scaleBits Bits.capBits
  gcongr <;> omega

theorem score_within (hb : b ≤ B) :
    Within B (Data.scoreBits b (Fintype.card I)) 500 :=
  Data.score_within a.large hb a.inputs

end Grammar.Resources

end IntervalSums.Signed.Gram
