/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateSource
public import IntervalSums.CompactSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting generation of every candidate, before the legality test
-/
namespace IntervalSums.Enumerate
open Enumeration Protocol Optimization

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000
set_option exponentiation.threshold 4096

variable {n H D m R : ℕ} {S A : Type} {s : Input S} {a : Input A}

/-- A common base for the generation bounds. -/
structure Parameters (n H D m R : ℕ) : Prop where
  large : 20 ≤ R
  cuts : n+2 ≤ R
  height : H+2 ≤ R^4
  leading : 2^D ≤ R
  packets : 2^(165388 * 2^m) ≤ R

namespace Parameters

variable (p : Parameters n H D m R)
include p

theorem base : 3 ≤ R := (by decide : 3 ≤ 20).trans p.large

theorem resolution : 2^m ≤ R :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 165388)).trans
    (Nat.lt_two_pow_self.le.trans p.packets)

theorem gap_fit (hD : 0 < D) : (gaps H hD).Fits R 6 := by
  obtain ⟨hl,ht⟩ := gaps_bound H hD
  have ha := Nat.mul_le_mul p.height p.leading
  rw [← pow_succ] at ha
  have h := p.large
  refine ⟨p.base,hl.trans (ha.trans (Nat.pow_le_pow_right (by omega) (by decide))),?_⟩
  rw [show 6 = 5+1 by rfl,pow_succ,mul_comm]
  exact ht.trans (Nat.mul_le_mul (by omega) ha)

theorem tags_fit : (tags n m).Fits R 1036 := by
  obtain ⟨hl,ht⟩ := tags_size n m
  have hr := p.large
  have hn := p.cuts
  have hb : 4*(5*n+1) ≤ R^2 := by
    rw [pow_two]
    exact (by omega : 4*(5*n+1) ≤ 20*R).trans (Nat.mul_le_mul_right _ hr)
  have hc : Compact.tagBound n m ≤ R^1025 := by
    have hu := Nat.mul_le_mul p.packets (Nat.pow_le_pow_left hb 512)
    rwa [← pow_mul,← pow_succ'] at hu
  have hv : tagCost m ≤ R^11 := by
    have hw : 196000 ≤ R^5 :=
      (by decide : 196000 ≤ 20^5).trans (Nat.pow_le_pow_left hr _)
    rw [show 11 = 5+6 by rfl,pow_add]
    exact (tagCost_le m).trans (Nat.mul_le_mul hw (Nat.pow_le_pow_left p.resolution _))
  refine ⟨p.base,hl.trans (hc.trans (Nat.pow_le_pow_right (by omega) (by decide))),?_⟩
  rw [show 1036 = 11+1025 by rfl,pow_add]
  exact ht.trans (Nat.mul_le_mul hv hc)

theorem input_fit (hs : s.data.length ≤ R) : s.read.Fits R 1 :=
  ⟨p.base,by rwa [pow_one],by rwa [pow_one]⟩

theorem states_fit (hD : 0 < D) (hs : s.data.length ≤ R) :
    (states n H hD s).Fits R 27 := by
  have g := p.gap_fit hD
  have c := Fits.fins p.base (by rw [pow_one]; have := p.cuts; omega : n+1 ≤ R^1)
  have u := p.input_fit hs
  unfold states
  dsimp only
  apply Fits.map
  exact ((Fits.fins p.base p.height).prod (c.prod (c.prod (u.prod (u.prod (g.prod g))))))

theorem actions_fit (ha : a.data.length ≤ R) : (actions n a).Fits R 7 := by
  have i := Fits.fins p.base (by rw [pow_one]; have := p.cuts; omega : n ≤ R^1)
  exact (i.prod (p.input_fit ha)).option.option.option.map _ _

theorem sources_fit (hD : 0 < D) (hs : s.data.length ≤ R) :
    (sources n H m hD s).Fits R 1065 :=
  (p.states_fit hD hs).prod p.tags_fit.option

theorem candidates_fit (hD : 0 < D) (hs : s.data.length ≤ R) (ha : a.data.length ≤ R) :
    (candidates n H m hD s a).Fits R 3208 := by
  have x := p.states_fit hD hs
  have t := p.tags_fit.option
  have y : (branches (states n H hD s)).Fits R 58 := (x.prod x.option).option.map _ _
  exact (x.prod ((p.actions_fit ha).prod y)).prod (t.prod (t.prod t))

end Parameters
end IntervalSums.Enumerate
