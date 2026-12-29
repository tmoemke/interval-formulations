/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalTagCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Polynomial overhead per visit

Take the number of addresses, the mark resolution and an absolute
constant into account. Both checking and pricing are covered even
if charged on every visit to the dynamic program. Input tables,
including the transformed scales and heights, are accessed directly.
-/
namespace IntervalSums.Enumerate.Local

/-- Include fixed overhead for the ordinary rule, root labels and the
contribution of a letter. -/
def visitOps (m z : ℕ) := checkOps m z + priceOps m z + tagOps m + 1024

private def majorant (R : ℕ) :=
  let a := R+1
  let k := 2*(R+1)
  let c := coordOps R
  let p := 256*a + 3*c + 128
  let b := 3*(a*(p+2) + 128) + 6*p + 1024
  let r := k*(96*(b+1)+1) + (2*(k*128)+128) + 64
  let f := R*(r+1)+8
  let g := 256*a + 3*c + a*(4*(p+128)+4*a) + 512
  let s := loop k (loop (k+R) (loop 96 (loop 3 (3*g+32))))
  let r := loop a 4
  let t := loop 96 (loop 3 (loop k (loop k r + loop a r + 8))) + loop k (loop (2*k) 8) + 16
  loop k (3*c+256) + s + 128 + f + t + 1024

private theorem majorize {m z R : ℕ} (hm : 2^m ≤ R) (hz : z ≤ R) :
    visitOps m z ≤ majorant R := by
  have h : m ≤ R := Nat.lt_two_pow_self.le.trans hm
  simp only [tagOps,familyOps,visitOps,checkOps,openOps,slotsOps,slotOps,requestBound,keyOps,
    priceOps,rowOps,feeOps,billOps,rankOps,probeOps,coordOps,Full.cap,width,majorant,loop]
  gcongr

private theorem majorant_le {R : ℕ} (hr : 20 ≤ R) : majorant R ≤ R^12 := by
  have h₀ : 1 ≤ R^4 := Nat.one_le_pow _ _ (by omega)
  have h₁ : R^1 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : R^2 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : R^3 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at h₁
  rw [show 12 = 4+8 by rfl,pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 8))
  unfold majorant coordOps loop
  ring_nf
  omega

theorem visitOps_le {m z R : ℕ} (hr : 20 ≤ R) (hm : 2^m ≤ R) (hz : z ≤ R) :
    visitOps m z ≤ R^12 :=
  (majorize hm hz).trans (majorant_le hr)


theorem each_visit {n H B m : ℕ} {S A I Z : Type} [Fintype Z] [DecidableEq S]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ} (D : PriceData P L w)
    (e l j u : ℕ) (b : Protocol.Tag n m) (x y : Option (Protocol.Tag n m))
    (v v' : Decorated.State n H B S (Protocol.Tag n m)) :
    max (leaf D b l u).2 (node D e l j u b x y).2 + (price D e l u b).2 +
      (sameState v v').2 + 896 ≤ visitOps m (Fintype.card Z) := by
  have ht := max_le (leaf_le D b l u) (node_le D e l j u b x y)
  have hp := price_le D e l u b
  have hs := sameState_le v v'
  unfold visitOps
  omega

end IntervalSums.Enumerate.Local
