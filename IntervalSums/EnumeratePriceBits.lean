/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateArithmetic
public import IntervalSums.RationalPrice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit lengths of the local score arguments and corrections

The sum in a rank estimate counts at most q marks. Its rational
denominator is one, so even the exact arguments of the score
oracle need only logarithmically many bits in q.
-/
namespace IntervalSums.Enumerate.PriceData
open Finset Geometry

variable {n H m k h q b c : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)

def estimateBits (m H : ℕ) :=
  (Full.cap m+1+(H+1)) + (H+1+(m+1)+(m+1))

def argumentBits (m H b : ℕ) := estimateBits m H + estimateBits m H + b

private theorem hits_bits (hq : q ≤ 2^m) (f : ℕ → Bool) :
    Bits (m+1) (∑ a ∈ range (q-1), if f a then (1:ℚ) else 0) := by
  let s := (range (q-1)).filter (fun a => f a)
  have hc : s.card ≤ 2^m := by
    apply (card_filter_le ..).trans
    rw [card_range]
    omega
  have he : (s.card : ℚ) = ∑ a ∈ range (q-1), if f a then (1:ℚ) else 0 := by
    rw [← sum_filter]
    simp [s]
  rw [← he]
  exact Bits.nat hc

theorem estimate_bits (hh : h ≤ H) (hk : k < Full.cap m) (hq : q ≤ 2^m) {p : Fin 96}
    (hp : Allowed k 0 p (get k 0 p)) (t : Tests) (i : Fin 3) :
    Bits (estimateBits m H) (estimate h k q p t i) := by
  have ha : pick k 0 p i ≤ 2^(Full.cap m) := by
    have hu : pick k 0 p i / 2^k < 1 := (hp.parent i).trans_lt (by decide)
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),one_mul] at hu
    exact hu.le.trans (Nat.pow_le_pow_right (by decide) hk.le)
  have hd := (Bits.twoPow h).mono (Nat.succ_le_succ hh)
  exact ((Bits.nat ha).mul hd).add
    ((hd.div (Bits.nat hq)).mul (hits_bits hq (fun a => t i (a+1))))

theorem answer_bits {s a b : ℚ} {u v : ℕ} (hs : Bits u s) (ha : Bits v a) (hb : Bits v b) :
    Bits (v+v+u) (answer s a b) := by
  have hp := hs.pos
  exact (Bits.one.mono (by omega : 1 ≤ v+v+u)).smaller
    ((Bits.zero.mono (by omega : 1 ≤ v+v+u)).larger ((hb.sub ha).div hs))

/-- The oracle need only accept bounded rational arguments in the unit square. -/
def Oracle (m b c : ℕ) :=
  ∀ z x y, Bits (argumentBits m H b) x → Bits (argumentBits m H b) y →
    x ∈ Set.Icc (0:ℚ) 1 → y ∈ Set.Icc (0:ℚ) 1 → Bits c (D.score z x y)

theorem correction_bits (hs : D.Oracle m b c) (z : Z) (p : Part) {x y : ℚ}
    (hx : Bits (argumentBits m H b) x) (hy : Bits (argumentBits m H b) y)
    (hu : x ∈ Set.Icc (0:ℚ) 1) (hv : y ∈ Set.Icc (0:ℚ) 1) :
    Bits (4*c) (D.correction z p x y) := by
  have h₁ := Bits.one.mono hx.pos
  have he : (1:ℚ) ∈ Set.Icc (0:ℚ) 1 := ⟨zero_le_one,le_refl _⟩
  have a := hs z x y hx hy hu hv
  have d := hs z x 1 hx h₁ hu he
  have e := hs z 1 y h₁ hy he hv
  have f := hs z 1 1 h₁ h₁ he he
  cases p with
  | left => exact (d.sub f).mono (by omega)
  | right => exact (e.sub f).mono (by omega)
  | joint => exact (((a.sub d).sub e).add f).mono (by omega)

theorem localValue_bits (hs : D.Oracle m b c) (hv : ∀ z, Bits b (D.scale z))
    (hh : h ≤ H) (hk : k < Full.cap m) (hq : q ≤ 2^m)
    (l r : ℕ) (p : Fin 96) (z : Z) (t : Tests) :
    Bits (4*c+1) (D.localValue l r h k q p z t) := by
  dsimp only [localValue]
  split
  · rename_i ht
    have hg := ((D.passes_eq l r k q p z t).mp ht).1
    have hr := estimate_bits hh hk hq hg t
    exact (D.correction_bits hs z _ (answer_bits (hv z) (hr 0) (hr 1))
      (answer_bits (hv z) (hr 1) (hr 2)) (answer_mem ..) (answer_mem ..)).mono (by omega)
  exact Bits.zero.mono (by omega)

variable [Fintype Z]

theorem bill_bits (hs : D.Oracle m b c) (hv : ∀ z, Bits b (D.scale z))
    (hk : k < Full.cap m) (e l r : ℕ) (f : Prices.Report) (z : Z) (p : Fin 96) :
    Bits (4*c+1) (D.bill m e l r f z k p) := by
  dsimp only [bill]
  split
  · have hh : D.level z ≤ H := by rw [D.level_eq]; exact L.height_le _
    exact D.localValue_bits hs hv hh hk
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m (k/2))) _ _ _ _ _
  exact Bits.zero.mono (by omega)

def incomeBits (m W c Z : ℕ) := Z * (W + (Full.cap m*(96*(4*c+1)+1)+1)) + 1

theorem income_bits {W : ℕ} (hs : D.Oracle m b c) (hv : ∀ z, Bits b (D.scale z))
    (hw : ∀ z, Bits W (D.weight z)) (e l r : ℕ) (f : Prices.Report) :
    Bits (incomeBits m W c (Fintype.card Z)) (D.income m e l r f) := by
  have hp (z : Z) (k : ℕ) (hk : k ∈ range (Full.cap m)) :=
    Bits.sum univ (D.bill m e l r f z k) (fun p _ =>
      D.bill_bits hs hv (mem_range.mp hk) e l r f z p)
  have hc := Bits.sum univ _ (fun z _ =>
    (hw z).mul (Bits.sum (range (Full.cap m)) _ (hp z)))
  simpa only [incomeBits,card_univ,Fintype.card_fin,card_range] using! hc

end IntervalSums.Enumerate.PriceData
