import IntervalSums.GramInputReadersGates
import IntervalSums.GramCompleteBranches
import IntervalSums.GramMarginalClosed
import IntervalSums.GramInputReadersPlan

/-!
# Choosing and printing a rational LP

The grammar tuple fixes the frame. The input supplies the coordinates
for its header tests. The printer selects the moment, scale, coordinate
weights and branch without an objective.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Mixed Lower

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {N L b c n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (s : Enumerate.Input S) (a : Enumerate.Input A)
    [Fintype A] [Fintype Z] [DecidableEq I] [DecidableEq S] [DecidableEq Z] [DecidableEq A]
    [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

local notation "V₀" => d.model ε q hn he he'
local notation "F₀" => d.modelPrices ε q hn he he'
local notation "t₀" => d.coords_eq ε q (d.matches ε q hn he he') hμ
local notation "m₀" => Upper.height 17 (1/(ε:ℝ))
local notation "k₀" => Grammar.memoryAt (ε:ℝ)
local notation "Tuple" => TurnRead.Choice P V₀ k₀
local notation "Nodes" => Grammar.Nodes n (V₀).H (Scale.digits ε) k₀ S
local notation "C₀" => Candidates.degree


variable (p : Parameters.Power)

/- Specialize the frame and gate constructors at the input alphabet before
passing them to the printer. The real scale model then erases in compilation. -/
section
variable (m M k : ℕ) (w : Bool)
local notation "TupleAt" => TurnRead.Choice P V₀ k
def inputFullPlan : FullPlan n m M TupleAt := FramePlan.direct (d.coords ε q w)
def inputCodedPlan : CodedPlan n m M TupleAt := FramePlan.coded (d.coords ε q false) M
def inputFullGate : FullGate n m M TupleAt := Position.localGate (Position.ordinaryInput d ε q hn he he' (d.coords ε q w))
def inputCodedGate : CodedGate n m TupleAt := Position.codedGate (Position.compressedInput d ε q hn he he' (d.coords ε q false) M)
end

def printLP : Printed n A Z :=
  let Q := 1/ε
  let m := Parameters.depth 17 Q
  if Parameters.useLocal p n Q then
    let M := Parameters.order p n Q
    let w := Parameters.useMass p n Q
    localPrint (k := Size.memory m) (m := m) (M := M) d ε q hn he he' hμ w s a
      (inputFullPlan d ε q hn he he' m M (Size.memory m) w) (inputFullGate d ε q hn he he' m M (Size.memory m) w)
  else
    let M := Parameters.order .infty n Q
    codedPrint (k := Size.memory m) (m := m) (M := M) d ε q hn he he' hμ s a
      (inputCodedPlan d ε q hn he he' m M (Size.memory m)) (inputCodedGate d ε q hn he he' m M (Size.memory m))

noncomputable section

/-- Only the branch selected by rational arithmetic needs a decoding proof. -/
def Decodes : Prop :=
  letI : DecidableEq Tuple := tupleEquality
  let M := moment p.real n (1/(ε:ℝ))
  let M' := moment .infty n (1/(ε:ℝ))
  let w := Parameters.useMass p n (1/ε)
  if Parameters.useLocal p n (1/ε) then
    ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
      LocalSecond P V₀ μ hμ w m₀ M (fullMain (m := m₀) (M := M) (k := k₀) (P := P) (FramePlan.direct (d.coords ε q w))
        (Position.localGate (Position.ordinary (d.coords ε q w)))) p.real
  else
    ∀ [_inst : Fintype (Legal (TurnRead.base P V₀ k₀))],
      CodedSecond P V₀ μ hμ m₀ M' (codedMain (m := m₀) (M := M') (k := k₀) (P := P) (FramePlan.coded (d.coords ε q false) M')
        (Position.codedGate (Position.compressed (d.coords ε q false) M'))) p.real

variable [Fintype S]

theorem printLP_result (v r : ℕ) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hμ' : ∀ i, 0 < μ i) (ht : ∑ i, μ i = 1) :
    Result P μ p.real ε N L v r
      (printLP d ε q hn he he' hμ s a p) (Decodes d ε q hn he he' hμ p) := by
  letI : DecidableEq Tuple := tupleEquality
  have hQ : 1 ≤ (1/ε:ℚ) := (one_le_div he).mpr he'
  have hpos := zero_lt_one.trans_le hQ
  have hm : Parameters.depth 17 (1/ε) = m₀ := by
    rw [Parameters.depth_eq 17 hpos,Rat.cast_div,Rat.cast_one]
  have hM (u : Parameters.Power) :
      Parameters.order u n (1/ε) = moment u.real n (1/(ε:ℝ)) := by
    rw [Parameters.order_eq u n hpos,Rat.cast_div,Rat.cast_one]
  unfold printLP Decodes
  dsimp only
  rw [hm, hM p, hM .infty]
  cases h : Parameters.useLocal p n (1/ε) with
  | true =>
    have hh := Parameters.local_case p n hQ h
    rw [Rat.cast_div,Rat.cast_one] at hh
    simp only [if_true,inputFullPlan,inputFullGate,Position.ordinaryInput_eq]
    have hx : ((1/ε:ℚ):ℝ) ≤ (2:ℝ)^m₀ := by
      rw [Rat.cast_div,Rat.cast_one]
      have hR : 1 ≤ 1/(ε:ℝ) := by
        simpa only [Rat.cast_div,Rat.cast_one] using (show (1:ℝ) ≤ ((1/ε:ℚ):ℝ) by exact_mod_cast hQ)
      exact cover 17 hR
    have hc₀ := Parameters.mass_spec p n hpos hx
    rw [Rat.cast_div,Rat.cast_one] at hc₀
    have hres := local_result d ε q hn he he' hμ (Parameters.useMass p n (1/ε)) s a v r p.real
      (FramePlan.direct (d.coords ε q (Parameters.useMass p n (1/ε))))
      (Position.localGate (Position.ordinary (d.coords ε q (Parameters.useMass p n (1/ε)))))
      hn' hN hi hs ha hz hL hh hc₀ hb ho hc (Position.localGate_fit _)
      (by
        intros
        exact full_counts (k := k₀) P V₀ μ hμ (Parameters.useMass p n (1/ε)) hn (d.coords ε q (Parameters.useMass p n (1/ε)))
          (Nat.le_add_left _ _) (t₀ (Parameters.useMass p n (1/ε))) _) hμ' ht
    exact hres
  | false =>
    have hh := Parameters.coded_case p n hQ h
    rw [Rat.cast_div,Rat.cast_one] at hh
    simp only [Bool.false_eq_true,if_false,inputCodedPlan,inputCodedGate,Position.compressedInput_eq]
    have hres := coded_result d ε q hn he he' hμ s a v r p.real
      (FramePlan.coded (d.coords ε q false) _)
      (Position.codedGate (Position.compressed (d.coords ε q false) (moment .infty n (1/(ε:ℝ)))))
      hn' hN hi hs ha hz hL hh hb ho hc (Position.codedGate_fit _)
      (by
        intros
        exact compressed_counts (k := k₀) P V₀ μ hμ hn (d.coords ε q false)
          (Nat.le_add_left _ _) (t₀ false) _) hμ' ht
    exact hres

end
end IntervalSums.TurnRead.Physical.Build.Closed
