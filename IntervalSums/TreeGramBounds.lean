/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramMatrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common denominators in the tree Gram calculation

`Bound D k m x` records a representative of x with denominator D^k
and numerator at most m in absolute value. Passing to lowest terms
can only decrease each bound.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {X : Type} {D k l r m n b a N : ℕ} {x y : ℚ}

def Bound (D k m : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, x = (z:ℚ) / (D:ℚ)^k ∧ z.natAbs ≤ m

namespace Bound

theorem zero : Bound D k m 0 := ⟨0,by simp,by simp⟩

theorem mono (h : Bound D k m x) (hm : m ≤ n) : Bound D k n x := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz,he.trans hm⟩

theorem add (h : Bound D k m x) (g : Bound D k n y) : Bound D k (m+n) (x+y) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := g
  exact ⟨u+v,by rw [Int.cast_add,add_div],(Int.natAbs_add_le _ _).trans (Nat.add_le_add hu hv)⟩

theorem mul (h : Bound D k m x) (g : Bound D l n y) : Bound D (k+l) (m*n) (x*y) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := g
  exact ⟨u*v,by rw [Int.cast_mul,pow_add,div_mul_div_comm],
    by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hu hv⟩

theorem promote (h : Bound D k m x) (hd : 0 < D) (l : ℕ) : Bound D (k+l) (m * D^l) x := by
  have he : Bound D l (D^l) 1 :=
    ⟨↑(D^l:ℕ),by push_cast; rw [div_self (by positivity)],by simp⟩
  simpa only [mul_one] using h.mul he

theorem sum (s : Finset X) (f : X → ℚ) (hf : ∀ i, Bound D k m (f i)) :
    Bound D k (s.card*m) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (hf i).add ih

theorem reduced (h : Bound D k m x) (hd : 0 < D) : x.num.natAbs ≤ m ∧ x.den ≤ D^k := by
  obtain ⟨u,hu,hm⟩ := h
  have hD : (↑(D^k : ℕ) : ℤ) ≠ 0 := by positivity
  obtain ⟨c,hc,hc'⟩ := Rat.num_den_mk hD (q := x) (n := u)
    (by rw [Rat.divInt_eq_div]; push_cast; exact hu)
  have hc0 : c ≠ 0 := by intro he; apply hD; rw [hc',he,zero_mul]
  have hp : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
  rw [hc,Int.natAbs_mul] at hm
  have hh := congrArg Int.natAbs hc'
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at hh
  exact ⟨(Nat.le_mul_of_pos_left _ hp).trans hm,
    (Nat.le_mul_of_pos_left _ hp).trans_eq hh.symm⟩

end Bound

/-- After multiplying in subtrees with total capacity h, a node has
room for four factors of b, covering one transition weight, the two
child-state sums and the sum over tuple labels. -/
def Room (D b a h : ℕ) (x : ℚ) := Bound D (h+1) (b^a * (b^4)^h) x

namespace Room

theorem zero : Room D b a k 0 := Bound.zero

theorem atom (h : Bound D 1 b x) : Room D b 1 0 x := by simpa [Room] using h

theorem mono (h : Room D b a k x) (hb : 1 ≤ b) (ha : a ≤ r) : Room D b r k x :=
  Bound.mono h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb ha))

theorem promote (h : Room D b a k x) (hd : 0 < D) (hb : D ≤ b) (hk : k ≤ l) :
    Room D b a l x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold Room at h ⊢
  rw [Nat.add_right_comm k j 1,pow_add _ k j,← mul_assoc]
  exact (h.promote hd j).mono (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (hb.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)) _))

theorem mul (h : Room D b a k x) (g : Bound D l ((b^4)^l) y) :
    Room D b a (k+l) (x*y) := by
  unfold Room at h ⊢
  rw [Nat.add_right_comm k l 1,pow_add _ k l,← mul_assoc]
  exact h.mul g

theorem sum [Fintype X] (s : Finset X) (f : X → ℚ) (hf : ∀ i, Room D b a k (f i))
    (hX : Fintype.card X ≤ b) : Room D b (a+1) k (∑ i ∈ s, f i) := by
  unfold Room at hf ⊢
  refine (Bound.sum s f hf).mono ?_
  rw [pow_succ' b a,mul_assoc]
  exact Nat.mul_le_mul_right _ ((card_le_univ s).trans hX)

theorem close (h : Room D b a k x) (hb : 1 ≤ b) (ha : a ≤ 4) :
    Bound D (k+1) ((b^4)^(k+1)) x := by
  rw [pow_succ' _ k]
  exact h.mono hb ha

end Room

/-- A bound on the two integers stored for a rational in lowest terms. -/
def Fits (bits : ℕ) (x : ℚ) := x.num.natAbs ≤ 2^bits ∧ x.den ≤ 2^bits

theorem Bound.fits (h : Bound D k ((b^4)^k) x) (hd : 0 < D) (hb : D ≤ b)
    (hk : k ≤ N) (hr : b ≤ 2^r) :
    Fits (r * 4 * N) x := by
  have he : (b^4)^k ≤ 2^(r * 4 * N) := by
    rw [pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hr 4) k).trans
      (Nat.pow_le_pow_right (by positivity) hk)
  obtain ⟨hn,hu⟩ := h.reduced hd
  refine ⟨hn.trans he,hu.trans (le_trans ?_ he)⟩
  exact Nat.pow_le_pow_left (hb.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)) _

end IntervalSums.Flow.TreeGram
