/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramVerified
public import IntervalSums.GramReaderCostPrint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single rational LP from the input tables

The same output has the two approximation guarantees, the size bound
and a bound on the cost of constructing the reader tables and the matrix.
The numerical length includes the masses and the finite exponent.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Mixed Lower

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable {N L b c n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (s : Enumerate.Input S) (a : Enumerate.Input A)
    [Fintype A] [Fintype Z] [DecidableEq I] [DecidableEq S] [DecidableEq Z] [DecidableEq A]
    [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

local notation "C₀" => Candidates.degree

variable (p : Parameters.Power) [Fintype S]

theorem printLP_construction (v r : ℕ) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hbL : b ≤ L) (hmass : ∀ i, Enumerate.Bits L (d.mass i))
    (hpower : ReaderCost.PowerBits L p) (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1) :
    (printLP d ε q hn he he' hμ s a p).Correct P μ p.real ε
      (Candidates.bound p.real n N (1/(ε:ℝ)) (Time.D' C₀ 56))
      (Candidates.bound p.real n L (1/(ε:ℝ)) (Grammar.workDegree C₀ readerPower v r)) r L ∧
    TimeBound d ε q hn he he' hμ s a p N L b c v r :=
  ⟨printLP_correct d ε q hn he he' hμ s a p v r hn' hN hi hs ha hz hL hb ho hc hμ' ht,
    printLP_time d ε q hn he he' hμ s a p v r hn' hN hi hs ha hz hL hb ho hc hbL hmass hpower⟩

end IntervalSums.TurnRead.Physical.Build.Closed
