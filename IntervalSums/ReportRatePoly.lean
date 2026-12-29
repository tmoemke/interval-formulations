/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportRate
public import IntervalSums.MixedPrintedSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Inequalities of the actual sparse mixed LP
Count nonnegativity, root support, balance, normalization and expected
charge, as well as two inequalities for each visible coordinate. -/
namespace IntervalSums.ReportRaw
open MixedPivot MixedService Machine Adaptive.Cap
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000

private structure Degree (a m k : ℕ) : Prop where
  le : m ≤ a ^ k

private theorem unit {a m : ℕ} (h : m ≤ a) : Degree a m 1 := ⟨by simpa⟩

namespace Degree
variable {a m n k l : ℕ}

private theorem weaken (u : Degree a m k) (v : n ≤ m) : Degree a n k :=
  ⟨v.trans u.le⟩

private theorem times (u : Degree a m k) (v : Degree a n l) : Degree a (m*n) (k+l) := by
  constructor; rw [pow_add]; exact Nat.mul_le_mul u.le v.le

private theorem power (u : Degree a m k) (l : ℕ) : Degree a (m^l) (k*l) := by
  constructor; rw [pow_mul]; exact Nat.pow_le_pow_left u.le _

private theorem bigger (u : Degree a m k) (v : Degree a n l) (h : 2 ≤ a) :
    Degree a (max m n) (max k l) :=
  ⟨max_le (u.le.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    (v.le.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))⟩

private theorem plus (u : Degree a m k) (v : Degree a n l) (h : 2 ≤ a) :
    Degree a (m+n) (max k l + 1) := by
  have b : max m n ≤ a^max k l := (bigger u v h).le
  constructor
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul b h)
  omega

end Degree

theorem polynomial {L g v n m B b s t : ℕ}
    (hL : 2 ≤ L) (hn : n ≤ L) (hm : m ≤ L) (hg : g ≤ L) (hv : v ≤ L)
    (hs : s ≤ MixedPivot.nodes g m n B * 2^b * vertices v n B ^ 2)
    (ht : t ≤ actions g m n B * 2^b * vertices v n B *
      max (vertices v n B) (MixedPivot.letters g n B) ^ 3) :
    t + 4*s + 3 + 2 * Case.visible g m n ≤ (L + 2^B + 2^b + 2)^43 := by
  let a := L + 2^B + 2^b + 2
  have hb : 0 ≤ (2:ℕ)^b := Nat.zero_le _
  have hB : 0 ≤ (2:ℕ)^B := Nat.zero_le _
  have h : 2 ≤ a := by unfold a; omega
  have n1 := unit (a := a) (m := n+1) (by unfold a; omega)
  have n2 := unit (a := a) (m := n+2) (by unfold a; omega)
  have i := unit (a := a) (m := m) (by unfold a; omega)
  have i1 := unit (a := a) (m := m+1) (by unfold a; omega)
  have j := unit (a := a) (m := g) (by unfold a; omega)
  have w := unit (a := a) (m := v) (by unfold a; omega)
  have m2 := unit h
  have m3 := unit (a := a) (m := 3) (by unfold a; omega)
  have m4 := unit (a := a) (m := 4) (by unfold a; omega)
  have bits := unit (a := a) (m := 2^B) (by unfold a; omega)
  have stores := unit (a := a) (m := 2^b) (by unfold a; omega)
  have k : Degree a (blocks n) 3 := n1.times (n1.times m2)
  have l : Degree a (MixedPivot.letters g n B) 6 := n1.times (j.times ((n1.times bits).power 2))
  have u : Degree a (vertices v n B) 5 := n2.times ((w.times (n1.times bits)).times m2)
  have x : Degree a (MixedPivot.nodes g m n B) 11 :=
    k.plus ((k.times l).times i1) h
  have y : Degree a (actions g m n B) 16 :=
    ((k.times l).times l).plus (((k.times l).times (i.times m2)).plus (k.times l) h) h
  have ds : Degree a s 22 := ((x.times stores).times (u.power 2)).weaken hs
  have dt : Degree a t 40 := (((y.times stores).times u).times ((u.bigger l h).power 3)).weaken ht
  have z : Degree a (Case.visible g m n) 5 := (((n1.times j).plus n1 h).plus i h).plus i h
  have result : Degree a _ 43 := ((dt.plus (m4.times ds) h).plus m3 h).plus (m2.times z) h
  exact result.le

end
end IntervalSums.ReportRaw
