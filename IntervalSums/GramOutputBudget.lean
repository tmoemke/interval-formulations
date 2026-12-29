/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOutputSize
public import IntervalSums.RationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Polynomial state counts in the common enumeration budget
-/
namespace IntervalSums.Signed.Gram.Literal
open Enumerate

variable {n m B : ℕ} (hB : 27 ≤ B) (hn : n ≤ B)
    (hm : 2^m ≤ B) (hp : 2^(2^m) ≤ B) (hk : 2^Full.cap m ≤ B)

include hn hB hm hp

theorem count_fits : Within B (countLimit n m) 20 := by
  have hc := Within.one hm
  have hd := Within.one hp
  have hb : 2 ≤ B := by omega
  have ha := Within.one (show 10 ≤ B by omega)
  have he := Within.one hb
  have hx := ha.mul (Within.one hn)
  have hu := ((Within.add hb hx he).mul (hx.mul he)).mul (hd.mul hd)
  exact Within.raise hb (Within.add hb (Within.one (show 1 ≤ B by omega))
    (hc.mul (hu.mul (Within.one (show 3 ≤ B by omega))))) (by decide)

theorem reader_fits : Within B (readerLimit n m) 64 := by
  have hc := count_fits hB hn hm hp
  have hb : 2 ≤ B := by omega
  have h := Within.one hb
  have hi := Within.one hB
  exact Within.raise hb (h.mul ((Within.one (show 4 ≤ B by omega)).mul
    (h.mul ((hi.mul hi).mul (h.mul (hc.mul hc)))))) (by decide)

include hk in
theorem output_fits : Within B (outputLimit n m) 100 := by
  have hc := reader_fits hB hn hm hp
  have hd := Within.one hm
  have hf := Within.one hk
  have hb : 2 ≤ B := by omega
  have h := Within.add hb (Within.one hn) (Within.one (show 1 ≤ B by omega))
  exact Within.raise hb (((((Within.one (show 9 ≤ B by omega)).mul hf).mul
    (hd.pow 3)).mul (h.pow 6)).mul hc) (by decide)

omit hn hm in
theorem row_fits : Within B (2^(6*2^m+12)) 18 := by
  rw [pow_add, Nat.mul_comm 6, pow_mul]
  have hc := Within.one hp
  exact (hc.pow 6).mul ((Within.one (show 2 ≤ B by omega)).pow 12)

theorem direct_fits :
    Within B (readerLimit n m * (2^(6*2^m+12) * 2^(6*2^m+12))) 100 :=
  (reader_fits hB hn hm hp).mul ((row_fits hB hp).mul (row_fits hB hp))

end IntervalSums.Signed.Gram.Literal

