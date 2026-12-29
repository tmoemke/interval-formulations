/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineEmit
public import IntervalSums.MachinePrinted

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The last machine stage of the interval LP printer

Both branches produce a smaller Gram table. The choice of branch and
the table are computed by the original Lean procedures. The tape-time
bound starts with the serialization of this table.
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

variable (p : Parameters.Power)

def prepareLP : Prepared n A Z :=
  let Q := 1/ε
  let m := Parameters.depth 17 Q
  if Parameters.useLocal p n Q then
    let M := Parameters.order p n Q
    let w := Parameters.useMass p n Q
    localPrepare (k := Size.memory m) (m := m) (M := M) d ε q hn he he' hμ w s a
      (inputFullPlan d ε q hn he he' m M (Size.memory m) w) (inputFullGate d ε q hn he he' m M (Size.memory m) w)
  else
    let M := Parameters.order .infty n Q
    codedPrepare (k := Size.memory m) (m := m) (M := M) d ε q hn he he' hμ s a
      (inputCodedPlan d ε q hn he he' m M (Size.memory m)) (inputCodedGate d ε q hn he he' m M (Size.memory m))

theorem prepareLP_eq :
    (prepareLP d ε q hn he he' hμ s a p).lp = printLP d ε q hn he he' hμ s a p := by
  unfold prepareLP printLP
  dsimp only
  split <;> rfl

variable [Fintype S]
attribute [local instance] Prepared.finite Prepared.equal

/-- Both choices of the printer feed the same finite control. The time
for the last stage is measured from the prepared Gram tape. The earlier
operation allowance and the tape length use the same coefficient width. -/
theorem printLP_tapes (v r : ℕ) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hbL : b ≤ L) (hmass : ∀ i, Enumerate.Bits L (d.mass i))
    (hpower : ReaderCost.PowerBits L p) (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1) :
    let B := prepareLP d ε q hn he he' hμ s a p
    let size := Candidates.cappedBound p.real n N (1/(ε:ℝ)) (Time.D' C₀ 56)
    let work := Candidates.cappedBound p.real n L (1/(ε:ℝ))
      (Grammar.workDegree C₀ readerPower v r)
    B.lp = printLP d ε q hn he he' hμ s a p ∧
    B.lp.Correct P μ p.real ε size work r L ∧
    ∃ w : ℕ, (∀ i j, TreeGram.Fits w (B.lp.row i j)) ∧
      ((B.lp.data.ops * (L + Grammar.stepBits w)^r : ℕ) : ℝ) ≤ work ∧
      ∀ o : Enumerate.Input B.Key,
        let m := o.data.length
        let x := B.input o.data
        let y := B.output o.data
        x.length ≤ m * (m * (4*w+8) + 2) + 1 ∧
        Machine.Assemble.Computes Machine.Blocks.program (20*x.length+2) x y ∧
        y.length ≤ 3*x.length ∧ Machine.Blocks.coefficient o.data y = B.lp.row := by
  intro B size work
  have heq : B.lp = printLP d ε q hn he he' hμ s a p := prepareLP_eq ..
  have hh : B.lp.Correct P μ p.real ε size work r L := by
    rw [heq]
    exact (printLP_capped d ε q hn he he' hμ s a p v r hn' hN hi hs ha hz hL hb ho hc
      hbL hmass hpower hμ' ht).1
  obtain ⟨w, hw, hc⟩ := hh.2.2
  exact ⟨heq, hh, w, hw, hc, fun o =>
    ⟨B.input_length o.data hw, B.run o.data o.nodup o.complete⟩⟩

end IntervalSums.TurnRead.Physical.Build.Closed
