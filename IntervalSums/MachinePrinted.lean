/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryRates
public import IntervalSums.GramConstruction
public import IntervalSums.MachineMatrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Access to the rational formulation at the capped rate

The very same printed matrix has the capped size and operation bounds.
The bit width that pays for an operation also bounds the length of every
dense encoding of the matrix. After materialization the four-tape query
machine reads any specified coefficient in linear time and space. The
printer itself is charged in the original bit-operation model.
-/
namespace IntervalSums.Signed.Gram
open Mixed Upper Lower

noncomputable def Candidates.cappedBound (p : Exponent) (n N : ℕ) (Q : ℝ) (C : ℕ) :=
  (2:ℝ)^((C:ℝ) * (Q * cappedRate p n Q)) * (N:ℝ)^(5*C)

namespace Printed

variable {n : ℕ} {S A I Z : Type} [Fintype A] [Fintype Z]
    [DecidableEq A] [DecidableEq Z]

/-- Row and column orders are explicit. The work bound and the encoded
length bound use a common coefficient width. -/
def Readable (q : Printed n A Z) (work : ℝ) (r L : ℕ) : Prop :=
  ∃ w : ℕ, (∀ i j, Flow.TreeGram.Fits w (q.row i j)) ∧
    ((q.data.ops * (L + Grammar.stepBits w)^r : ℕ) : ℝ) ≤ work ∧
    ∀ rows cols : List (Fields q.C (axes n A Z)),
      let tape := Machine.matrixTape rows cols q.row
      tape.length ≤ rows.length * (cols.length * (4*w+8) + 2) + 1 ∧
      ∀ (i : Fin rows.length) (j : Fin cols.length),
        Machine.Query.Computes (Machine.Query.input i j tape)
          (Machine.ratField (q.row (rows.get i) (cols.get j)))

theorem Correct.capped [Fintype I] [Nonempty I]
    {P : Instance n A S I Z} {μ : I → ℝ} {p : Exponent} {ε Q : ℝ}
    {N C D r L : ℕ} {q : Printed n A Z}
    (h : q.Correct P μ p ε (Candidates.bound p n N Q C) (Candidates.bound p n L Q D) r L)
    (hn : 2 ≤ n) (hN : n ≤ N) (hL : N ≤ L) (hQ : 1 ≤ Q) :
    q.Correct P μ p ε (Candidates.cappedBound p n N Q C)
      (Candidates.cappedBound p n L Q D) r L ∧
    q.Readable (Candidates.cappedBound p n L Q D) r L := by
  obtain ⟨happ, hs, w, hw, ht⟩ := h
  have hs' := hs.trans (cap_budget p C (hn.trans hN) hN hQ)
  have ht' := ht.trans (cap_budget p D ((hn.trans hN).trans hL) (hN.trans hL) hQ)
  exact ⟨⟨happ, hs', w, hw, ht'⟩, w, hw, ht', fun rows cols =>
    ⟨Machine.length_matrixTape rows cols hw, Machine.Lookup.matrix_query rows cols q.row⟩⟩

end Printed
end IntervalSums.Signed.Gram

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

/-- The capped rate for the actual printed LP and its operation count,
with a certified coefficient reader for the resulting matrix. -/
theorem printLP_capped (v r : ℕ) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hbL : b ≤ L) (hmass : ∀ i, Enumerate.Bits L (d.mass i))
    (hpower : ReaderCost.PowerBits L p) (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1) :
    let B := printLP d ε q hn he he' hμ s a p
    let size := Candidates.cappedBound p.real n N (1/(ε:ℝ)) (Time.D' C₀ 56)
    let work := Candidates.cappedBound p.real n L (1/(ε:ℝ))
      (Grammar.workDegree C₀ readerPower v r)
    B.Correct P μ p.real ε size work r L ∧ B.Readable work r L ∧
    TimeBound d ε q hn he he' hμ s a p N L b c v r := by
  obtain ⟨h, ht'⟩ := printLP_construction d ε q hn he he' hμ s a p v r hn' hN hi hs ha hz hL
    hb ho hc hbL hmass hpower hμ' ht
  have hQ : 1 ≤ 1/(ε:ℝ) :=
    (one_le_div (by exact_mod_cast he)).mpr (by exact_mod_cast he')
  obtain ⟨hcorrect, hread⟩ := h.capped hn' hN hL hQ
  exact ⟨hcorrect, hread, ht'⟩

end IntervalSums.TurnRead.Physical.Build.Closed
