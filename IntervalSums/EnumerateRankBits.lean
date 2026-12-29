/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateIndexBits
public import IntervalSums.EnumerateFeeBits
public import IntervalSums.EnumerateProducts
public import IntervalSums.RationalPriceCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arithmetic in the metered rank calculation

All three ranks may be evaluated before the guard on a correction.
This includes invalid patterns. The accumulators below allow arbitrary
subsets of the summation domains, independently of traversal order.
-/
namespace IntervalSums.Enumerate.Local
open Finset Geometry Packets Protocol PriceData

variable {b c H h k m q n W : ℕ}

theorem hit_count_bits (hq : q ≤ 2^m) (f : ℕ → Meter Bool)
    {s : Finset ℕ} (hs : s ⊆ range (q-1)) :
    Bits (m+1) (∑ a ∈ s, if (f (a+1)).1 then (1:ℚ) else 0) := by
  let t := s.filter (fun a => (f (a+1)).1)
  have hc : t.card ≤ 2^m := by
    apply (card_filter_le ..).trans
    apply (card_le_card hs).trans
    rw [card_range]
    omega
  have he : (∑ a ∈ s, if (f (a+1)).1 then (1:ℚ) else 0) = (t.card:ℚ) := by
    rw [← sum_filter]
    simp [t]
  rw [he]
  exact Bits.nat hc

theorem rank_bits (hh : h ≤ H) (hk : k < Full.cap m) (hq : q ≤ 2^m)
    (p : Fin 96) (i : Fin 3) (f : ℕ → Meter Bool) :
    Bits (estimateBits m H) (rank h k q p i f).1 := by
  have ha := Bits.nat ((pick_le k p i).trans (Nat.pow_le_pow_right (by decide)
    (Nat.succ_le_of_lt hk)))
  have hd := (Bits.twoPow h).mono (Nat.succ_le_succ hh)
  simp only [rank,total_val]
  exact (ha.mul hd).add ((hd.div (Bits.nat hq)).mul (hit_count_bits hq f (Subset.refl _)))

theorem score_operand_bits (hh : h ≤ H) (hk : k < Full.cap m) (hq : q ≤ 2^m)
    (p : Fin 96) (i j : Fin 3) (f : Fin 3 → ℕ → Meter Bool) {s : ℚ} (hs : Bits b s) :
    let x := (rank h k q p i (f i)).1
    let y := (rank h k q p j (f j)).1
    Bits (argumentBits m H b) ((y-x)/s) ∧ Bits (argumentBits m H b) (PriceData.answer s x y) := by
  intro x y
  have hx := rank_bits hh hk hq p i (f i)
  have hy := rank_bits hh hk hq p j (f j)
  exact ⟨(hy.sub hx).div hs, answer_bits hs hx hy⟩

variable {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)

theorem bill_bits_of_slot (hs : D.Oracle m b c) (hv : ∀ z, Bits b (D.scale z))
    (e l r : ℕ) (u : Tag n m) (z : Z) (hk : k < Full.cap m) (p : Fin 96) :
    Bits (4*c+1) (bill D e l r u z k p).1 := by
  rw [bill_val]
  exact D.bill_bits hs hv hk _ _ _ _ _ _

theorem partial_bill_bits (hs : D.Oracle m b c) (hv : ∀ z, Bits b (D.scale z))
    (e l r : ℕ) (u : Tag n m) (z : Z)
    {s : Finset ℕ} (ht : s ⊆ range (Full.cap m)) (t : ℕ → Finset (Fin 96)) :
    Bits (Full.cap m*(96*(4*c+1)+1)+1)
      (∑ k ∈ s, ∑ p ∈ t k, (bill D e l r u z k p).1) := by
  have hp (k : ℕ) (hk : k ∈ range (Full.cap m)) :=
    Bits.partialSum (f:=fun p => (bill D e l r u z k p).1)
      (fun p _ => bill_bits_of_slot D hs hv e l r u z (mem_range.mp hk) p) (subset_univ (t k))
  simpa only [card_univ,Fintype.card_fin,card_range] using Bits.partialSum hp ht

def rowBits (m W c : ℕ) :=
  W + (Full.cap m*(96*(4*c+1)+1)+1) + (W+feeBits m (Full.cap m))

theorem row_bits (hs : D.Oracle m b c) (hv : ∀ z, Bits b (D.scale z))
    (hw : ∀ z, Bits W (D.weight z))
    (e l r : ℕ) (u : Tag n m) (z : Z) :
    Bits (rowBits m W c) (row D e l r u z).1 := by
  have ha := partial_bill_bits D hs hv e l r u z (Subset.refl _) (fun _ => univ)
  simp only [row,total_val]
  apply Bits.sub ((hw z).mul ha)
  split
  · exact (hw z).absolute.mul (fee_bits ..)
  exact Bits.zero.mono (by unfold feeBits; omega)

theorem partial_price_bits (hs : D.Oracle m b c) (hv : ∀ z, Bits b (D.scale z))
    (hw : ∀ z, Bits W (D.weight z))
    (e l r : ℕ) (u : Tag n m) (t : Finset Z) :
    Bits (priceBits m W c (Fintype.card Z)) (∑ z ∈ t, (row D e l r u z).1) := by
  apply (Bits.partialSum (f:=fun z => (row D e l r u z).1)
    (fun z _ => row_bits D hs hv hw e l r u z) (subset_univ t)).mono
  unfold rowBits priceBits incomeBits localFeeBits
  rw [card_univ,mul_add]
  omega

end IntervalSums.Enumerate.Local
