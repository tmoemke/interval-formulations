/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderCostBranches
public import IntervalSums.GramComplete

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cost of the actual rational LP printer

The branch is the one computed by `Parameters.useLocal` on the rational
inputs. Both branches pay for generating the grammar and the candidate
frames, tabulating tests, and evaluating the Gram program with linear
reader-table scans. The proof does not depend on the decoding theorem.

The accounting is in the existing `Enumerate.Data.charge` model. A visit
reserves arithmetic on bounded operands, access to the scale table,
and evaluation of an input primitive (including a score). Frame jobs
include rejected proposals and key comparisons. The physical checks
pay for all pivots, boundary and probe slots, including prime selection
and prefix hashing. For `v` and `r` fixed, the resulting exponent
`Time.D' Candidates.degree (ReaderCost.power readerPower v 358 r)`
is independent of the instance and of the choice of branch.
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

noncomputable section

/-- `L` includes the numerical input widths, including the query masses
and the rational exponent in the finite case. `v` bounds the output width
of a score call and `r` is the exponent of the per-primitive charge. -/
def TimeBound (N L b c v r : ℕ) : Prop :=
  let lp := printLP d ε q hn he he' hμ s a p
  let w := Parameters.useMass p n (1/ε)
  let M := moment p.real n (1/(ε:ℝ))
  let M' := moment .infty n (1/(ε:ℝ))
  N ≤ L ∧ b ≤ L ∧ c ≤ L^v ∧ ReaderCost.PowerBits L p ∧
  (ReaderCost.start d ε q).1 = d.plan ε q ∧
  (ReaderCost.start d ε q).2 ≤ Enumerate.Counted.startup (Fintype.card I) ∧
  (∀ weighted h t, (ReaderCost.coordinate d ε q weighted h t).val =
        d.coords ε q weighted h t ∧
      (ReaderCost.coordinate d ε q weighted h t).ops ≤ ReaderCost.perVisit (Fintype.card I)) ∧
  (∀ weighted h t, t ≤ n+1 → Enumerate.Bits (Raw.endpointBits L (Fintype.card I))
    (d.coords ε q weighted h t)) ∧
  if Parameters.useLocal p n (1/ε) then
    localEstimate d ε q hn he he' hμ w s a v r p.real
      (inputFullPlan d ε q hn he he' m₀ M k₀ w)
      (inputFullGate d ε q hn he he' m₀ M k₀ w) L b c lp
  else
    codedEstimate d ε q hn he he' hμ s a v r p.real
      (inputCodedPlan d ε q hn he he' m₀ M' k₀)
      (inputCodedGate d ε q hn he he' m₀ M' k₀) L b c lp

variable [Fintype S]

theorem printLP_time (v r : ℕ) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hbL : b ≤ L) (hmass : ∀ i, Enumerate.Bits L (d.mass i))
    (hpower : ReaderCost.PowerBits L p) :
    TimeBound d ε q hn he he' hμ s a p N L b c v r := by
  have hQ : 1 ≤ (1/ε:ℚ) := (one_le_div he).mpr he'
  have hpos := zero_lt_one.trans_le hQ
  have hm : Parameters.depth 17 (1/ε) = m₀ := by
    rw [Parameters.depth_eq 17 hpos,Rat.cast_div,Rat.cast_one]
  have hM (u : Parameters.Power) :
      Parameters.order u n (1/ε) = moment u.real n (1/(ε:ℝ)) := by
    rw [Parameters.order_eq u n hpos,Rat.cast_div,Rat.cast_one]
  unfold TimeBound
  obtain ⟨hstart,hcost⟩ := ReaderCost.start_spec d ε q
  refine ⟨hL,hbL,hc,hpower,hstart,hcost,fun w u t =>
    ⟨ReaderCost.coordinate_eq d ε q w u t,ReaderCost.coordinate_ops d ε q w u t⟩,?_,?_⟩
  · intro weighted h t ht
    exact Raw.coordinate_bits (hb.length.trans (Nat.pow_le_pow_right (by decide) hbL))
      (d.level ε q) hmass d.endpoints weighted h t ht
  unfold printLP
  dsimp only
  rw [hm,hM p,hM .infty]
  cases h : Parameters.useLocal p n (1/ε) with
  | true =>
    have hh := Parameters.local_case p n hQ h
    rw [Rat.cast_div,Rat.cast_one] at hh
    simp only [if_true,inputFullPlan,inputFullGate]
    exact local_estimate d ε q hn he he' hμ (Parameters.useMass p n (1/ε)) s a v r p.real _ _
      hn' hN hi hs ha hz hL hh hb ho hc (Position.localGate_fit _) hbL
      (fun _ _ => ReaderCost.fromKey_short _ _ _ _)
  | false =>
    have hh := Parameters.coded_case p n hQ h
    rw [Rat.cast_div,Rat.cast_one] at hh
    simp only [Bool.false_eq_true,if_false,inputCodedPlan,inputCodedGate]
    exact coded_estimate d ε q hn he he' hμ s a v r p.real _ _
      hn' hN hi hs ha hz hL hh hb ho hc (Position.codedGate_fit _) hbL
      (fun _ _ => ReaderCost.fromKey_short _ _ _ _)

end
end IntervalSums.TurnRead.Physical.Build.Closed
