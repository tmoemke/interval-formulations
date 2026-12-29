/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportRatePoly
public import IntervalSums.ReportBranches

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The size of the printed LP at the selected exponent -/
namespace IntervalSums.ReportRaw.Raw
open MixedPivot MixedService Machine Adaptive.Cap
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open scoped Classical
variable {V G I : Type} {n L c : ℕ} [Fintype I] [DecidableEq I] (p : Raw V G I n)
    (hc : 0 < c) (r : Mixed.Exponent) [Fintype G]

def rowsAt (q : ℕ) :=
  let C := p.instanceOf q c hc
  letI : Fintype C.G := (inferInstance : Fintype G)
  C.inequalityCount q (p.reportGraph q)

def rowCount := p.rowsAt hc (p.selectedQ r)

variable [Fintype V]

theorem rowsAt_le (q : ℕ) (hL : 2 ≤ L) (hn : n ≤ L) (hm : Fintype.card I ≤ L)
    (hg : Fintype.card G ≤ L) (hv : Fintype.card V ≤ L) :
    p.rowsAt hc q ≤ (L + 2^p.bits q + 2^Adaptive.Cap.bits (p.config c hc) + 2)^43 := by
  let C := p.instanceOf q c hc
  let H := p.reportGraph q
  let _ : Fintype C.G := (inferInstance : Fintype G)
  let _ : Fintype C.V := (inferInstance : Fintype V)
  change C.inequalityCount q H ≤ _
  rw [Case.inequalityCount,show Fintype.card (Exact C.G C.I C.n) + Fintype.card C.I =
    Case.visible (Fintype.card C.G) (Fintype.card C.I) C.n by
      simp [Case.visible,Exact,PathCoord,Fintype.card_sum,Fintype.card_prod]]
  exact polynomial hL hn hm hg hv (C.row_size q H) (C.col_size q H)

theorem rows (hL : 2 ≤ L) (hn : n ≤ L) (hm : Fintype.card I ≤ L)
    (hg : Fintype.card G ≤ L) (hv : Fintype.card V ≤ L) :
    (p.rowCount hc r : ℝ) ≤ bound L (p.config c hc) p.Q (CutSize.factor L 1 r p.Q) 43 :=
  (Nat.cast_le.mpr (p.rowsAt_le hc (p.selectedQ r) hL hn hm hg hv)).trans
    (p.rate r (p.config c hc) hL hn hm 43)

theorem rows_one (hL : 2 ≤ L) (hn : n ≤ L) (hm : Fintype.card I ≤ L)
    (hg : Fintype.card G ≤ L) (hv : Fintype.card V ≤ L) :
    (p.rowsAt hc 1 : ℝ) ≤ bound L (p.config c hc) p.Q (2 * Lower.logTwo (2*p.Q)) 43 :=
  (Nat.cast_le.mpr (p.rowsAt_le hc 1 hL hn hm hg hv)).trans
    (p.rate_one (p.config c hc) hL hn hm 43)

end
end IntervalSums.ReportRaw.Raw
